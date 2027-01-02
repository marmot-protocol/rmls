{
  description = "Reproducible build environment and artifacts for rmls (RFC 9420 MLS)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = { self, nixpkgs, rust-overlay }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f system);
    in
    {
      packages = forAllSystems (system:
        let
          pkgs = import nixpkgs {
            inherit system;
            overlays = [ (import rust-overlay) ];
          };
          rustToolchain = pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;
          cargoVendorDir = pkgs.rustPlatform.importCargoLock {
            lockFile = ./Cargo.lock;
          };
        in
        {
          default = pkgs.stdenv.mkDerivation {
            pname = "rmls-reproducible";
            version = "0.1.0";
            src = self;

            nativeBuildInputs = [
              rustToolchain
              pkgs.python3
              pkgs.coreutils
              pkgs.gnused
              pkgs.gawk
            ];

            dontConfigure = true;

            buildPhase = ''
              runHook preBuild

              export HOME="$TMPDIR/home"
              export CARGO_HOME="$TMPDIR/cargo-home"
              export CARGO_TARGET_DIR="$TMPDIR/target"
              export RMLS_VENDOR_DIR="$TMPDIR/vendor"
              export RMLS_OFFLINE=1
              export SOURCE_DATE_EPOCH="${toString (self.lastModified or 0)}"

              mkdir -p "$HOME" "$CARGO_HOME"
              cp -rL "${cargoVendorDir}" "$RMLS_VENDOR_DIR"
              chmod -R u+w "$RMLS_VENDOR_DIR"
              rm -rf "$RMLS_VENDOR_DIR/.cargo" "$RMLS_VENDOR_DIR/Cargo.lock"

              cat > "$CARGO_HOME/config.toml" <<EOF
              [source.crates-io]
              replace-with = "vendored-sources"

              [source.vendored-sources]
              directory = "$RMLS_VENDOR_DIR"
              EOF

              ./scripts/reproducible-build.sh "$out"

              runHook postBuild
            '';

            dontInstall = true;
          };
        });

      devShells = forAllSystems (system:
        let
          pkgs = import nixpkgs {
            inherit system;
            overlays = [ (import rust-overlay) ];
          };
          rustToolchain = pkgs.rust-bin.fromRustupToolchainFile ./rust-toolchain.toml;
        in
        {
          default = pkgs.mkShell {
            packages = [
              rustToolchain
              pkgs.python3
              pkgs.git
              pkgs.coreutils
            ];
            env = {
              CARGO_INCREMENTAL = "0";
              TZ = "UTC";
              LC_ALL = "C";
            };
          };
        });
    };
}
