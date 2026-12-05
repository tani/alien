{
  description = "Build and test the clean Lean kernel checker";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/02c2b5b48355961ddce5bb2b7d5dd1a56449ed65";

  outputs = { nixpkgs, ... }: {
    devShells = nixpkgs.lib.genAttrs [ "x86_64-linux" "aarch64-linux" ] (system:
      let pkgs = nixpkgs.legacyPackages.${system}; in {
        default = pkgs.mkShellNoCC {
          packages = with pkgs; [ elan gnumake python3 sbcl ];
        };
      });
  };
}
