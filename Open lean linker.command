#!/bin/zsh
cd "${0:A:h}" || exit 1
if [[ -d "lean linker.app" ]]; then
    exec /usr/bin/open "lean linker.app"
fi
exec python3 app.py --open 0
