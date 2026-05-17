#!/bin/bash

# 1. Stop the script if any command fails
set -e

# 2. Ensure opam environment is loaded
eval $(opam env --shell=bash)

EXECUTABLE="dlx"

# 3. Forge Ouroboros (Compile the Rocq/Coq Project)
echo "🐉 Forging Dancing Links (Rocq build)..."
START_ROCQ=$SECONDS
make -j4
ELAPSED_ROCQ=$(( SECONDS - START_ROCQ ))
echo "   (Rocq build took ${ELAPSED_ROCQ}s)"
echo "------------------------------------"

# 4. Compile OCaml Engine
echo "🔨 Compiling OCaml Engine..."
START_OCAML=$SECONDS
ocamlfind ocamlopt -package zarith -linkpkg DancingLinks.mli DancingLinks.ml -o "$EXECUTABLE"
ELAPSED_OCAML=$(( SECONDS - START_OCAML ))
echo "   (OCaml took ${ELAPSED_OCAML}s)"
echo "------------------------------------"
