use std::path::PathBuf;
use std::process::Command;

fn main() {
    println!("cargo::rustc-check-cfg=cfg(has_zmls)");
    println!("cargo:rerun-if-env-changed=ZMLS_REPO");

    let Ok(zmls_env) = std::env::var("ZMLS_REPO") else {
        return;
    };
    let zmls_dir = PathBuf::from(zmls_env);
    let zig_ok = Command::new("zig")
        .arg("version")
        .output()
        .is_ok_and(|o| o.status.success());

    if !zmls_dir.join("src/root.zig").exists() || !zig_ok {
        println!(
            "cargo:warning=zmls bridge disabled (zmls_exists={}, zig_ok={}); running rmls <-> OpenMLS <-> mls-rs interop",
            zmls_dir.join("src/root.zig").exists(),
            zig_ok
        );
        return;
    }

    let out_dir = PathBuf::from(std::env::var("OUT_DIR").expect("OUT_DIR"));
    let lib_path = out_dir.join("libzmls_bridge.a");

    println!(
        "cargo:rerun-if-changed={}",
        zmls_dir.join("interop/bridge.zig").display()
    );
    println!(
        "cargo:rerun-if-changed={}",
        zmls_dir.join("src").display()
    );

    let status = Command::new("zig")
        .args([
            "build-lib",
            "-O",
            "ReleaseSafe",
            "-fPIC",
            "-lc",
            "-fcompiler-rt",
            "--dep",
            "zmls",
            &format!("-Mroot={}", zmls_dir.join("interop/bridge.zig").display()),
            "-O",
            "ReleaseSafe",
            "--dep",
            "backend",
            &format!("-Mzmls={}", zmls_dir.join("src/root.zig").display()),
            &format!("-Mbackend={}", zmls_dir.join("src/std.zig").display()),
            &format!("-femit-bin={}", lib_path.display()),
        ])
        .status()
        .expect("invoke zig build-lib for zmls interop bridge");
    assert!(status.success(), "zig build-lib failed for zmls bridge");

    println!("cargo:rustc-cfg=has_zmls");
    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=zmls_bridge");
}
