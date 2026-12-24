#!/usr/bin/env bash
# Installs the provers and the reference model checker, which the runner needs
# besides the packages of the workspace. Prints the environment to export.
set -euo pipefail

directory="${1:-$HOME/.cache/effect-formal}"
tlapm="https://github.com/tlaplus/tlapm/releases/download/1.6.0-pre/tlapm-1.6.0-pre-x86_64-linux-gnu.tar.gz"
tlc="https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar"

mkdir -p "$directory"
[ -x "$directory/tlapm/bin/tlapm" ] || curl -fsSL "$tlapm" | tar -xz -C "$directory"
[ -f "$directory/tla2tools.jar" ] || curl -fsSL -o "$directory/tla2tools.jar" "$tlc"

echo "export PATH=\"$directory/tlapm/bin:\$PATH\""
echo "export TLA2TOOLS_JAR=\"$directory/tla2tools.jar\""
