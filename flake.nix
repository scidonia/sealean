{
  description = "sealean — a Lean model of C semantics and the contract language over it";

  inputs = {
    # nixpkgs tracks `nixos-unstable`; no revision is written here. flake.lock records the
    # revision actually resolved, and `nix flake update nixpkgs` advances it.
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

    flake-parts.url = "github:hercules-ci/flake-parts";

    treefmt-nix.url = "github:numtide/treefmt-nix";
    treefmt-nix.inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs =
    inputs@{ flake-parts, ... }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [
        "x86_64-linux"
        "aarch64-linux"
      ];

      imports = [ inputs.treefmt-nix.flakeModule ];

      perSystem =
        { config, pkgs, ... }:
        let
          # The official binary release of Lean v4.35.0, the version `lean-toolchain` names.
          # The tarball is the exact build, so a store that lacks it downloads the release
          # rather than compiling a toolchain from source.
          leanRelease =
            {
              x86_64-linux = {
                suffix = "linux";
                hash = "sha256-colZekRUMkbJInuMrlAXZ+CVzhf21Ei5X8So3Jcmj20=";
              };
              aarch64-linux = {
                suffix = "linux_aarch64";
                hash = "sha256-yPD4o5IOg5cYsTQ+Z4H9gKPpsQJPvNcHjrMPVOgGsCg=";
              };
            }
            .${pkgs.stdenv.hostPlatform.system};
          lean4 = pkgs.stdenv.mkDerivation {
            pname = "lean4";
            version = "4.35.0";
            src = pkgs.fetchurl {
              url = "https://releases.lean-lang.org/lean4/v4.35.0/lean-4.35.0-${leanRelease.suffix}.tar.zst";
              inherit (leanRelease) hash;
            };
            nativeBuildInputs = [
              pkgs.autoPatchelfHook
              pkgs.zstd
            ];
            buildInputs = [
              pkgs.stdenv.cc.cc.lib
              pkgs.zlib
            ];
            sourceRoot = "lean-4.35.0-${leanRelease.suffix}";
            unpackPhase = ''
              tar --zstd -xf $src
            '';
            dontStrip = true;
            installPhase = ''
              mkdir -p $out
              cp -a ./. $out/
            '';
          };

          # The Pillow native check builds both Pillow trees against a Python whose headers,
          # `setuptools` and `pybind11` are importable.
          python = pkgs.python3.withPackages (ps: [
            ps.setuptools
            ps.pybind11
          ]);
        in
        {
          treefmt = {
            projectRootFile = "flake.nix";

            # The tracked tree is not treefmt-clean yet (mostly Markdown and shell
            # formatting), so the formatting check is left out of `nix flake check`;
            # `nix fmt` still formats with the configured programs.
            flakeCheck = false;

            programs = {
              deadnix.enable = true;
              mdformat.enable = true;
              nixfmt.enable = true;
              shellcheck.enable = true;
              shfmt.enable = true;
              statix.enable = true;
              taplo.enable = true;
            };
          };

          # The dev shell carries the pinned toolchain and what a build and the checks need:
          # a C compiler, clang for the AST dumps and the newuidmap admission shim, GNU make,
          # cmake and pkg-config for the native harnesses, Python with setuptools and pybind11
          # for the Pillow build, and the shell utilities the scripts call by name.
          devShells.default = pkgs.mkShell {
            name = "sealean";

            packages = [
              # `pkgs.clang` must precede `lean4`: the release tarball carries an
              # unwrapped `bin/clang` that lacks Nix's libc include path, and the
              # shell PATH follows this list.
              pkgs.clang
              lean4
              pkgs.gnumake
              pkgs.gnum4
              pkgs.cmake
              pkgs.pkg-config
              python
              pkgs.gawk
              pkgs.gnused
              pkgs.gnugrep
              pkgs.findutils
              pkgs.diffutils
              pkgs.bash
              pkgs.coreutils
              pkgs.git
              pkgs.jq
              pkgs.zstd
              # Last so the gcc wrapper's setup hook leaves `CC` and `NIX_CC`
              # pointing at the stock C compiler; `cc` and `clang` still resolve
              # to the clang wrapper earlier in PATH and both compile C.
              pkgs.stdenv.cc
              config.treefmt.build.wrapper
            ];

            shellHook = ''
              printf 'sealean: %s\n' "$(lean --version)"
            '';
          };
        };
    };
}
