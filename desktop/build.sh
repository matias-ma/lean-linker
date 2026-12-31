#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
bundle="lean linker.app/Contents"
mkdir -p "$bundle/MacOS" "$bundle/Resources"
cp desktop/LeanLinker.icns "$bundle/Resources/"
clang -fobjc-arc -framework Cocoa -framework WebKit desktop/main.m -o "$bundle/MacOS/LeanLinker"
cp desktop/Info.plist "$bundle/Info.plist"
codesign --force --sign - "lean linker.app"
