#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT

check() {
  local toolchain=$1 module=$2 source=${3:-$2.lean}
  local log="$build_dir/$module.log"
  if ! LEAN_PATH="$build_dir" elan run "$toolchain" lean \
    --root="$(dirname -- "$source")" -o "$build_dir/$module.olean" "$source" >"$log" 2>&1; then
    cat "$log" >&2
    return 1
  fi
  cat "$log"
  if grep -qi 'sorry' "$log"; then
    printf 'Lean reported sorry in %s\n' "$module" >&2
    return 1
  fi
  printf 'Checked %s (%s)\n' "$module" "$toolchain"
}

if ! command -v elan >/dev/null 2>&1; then
  printf 'Install elan and the toolchains listed in research/lean/README.md.\n' >&2
  exit 1
fi

check leanprover/lean4:v4.19.0 ParallelCertificate
check leanprover/lean4:v4.19.0 SML_C_Houdini
check leanprover/lean4:v4.19.0 SML_C_BuildTimed_Split
check leanprover/lean4:v4.19.0 SML_Compositional_Reachability
check leanprover/lean4:v4.19.0 SML_Binary64_vs_Reals
check leanprover/lean4:v4.19.0 SML_C_IC3ia_Lean_Bridge
check leanprover/lean4:v4.19.0 SML_C_MBP_LIA
check leanprover/lean4:v4.19.0 SML_Multi_Counter_Abstraction
check leanprover/lean4:v4.19.0 SML_Orbit_Quotient
check leanprover/lean4:v4.19.0 SML_Five_Verification_Theorems
check leanprover/lean4:v4.19.0 SML_Parameterized_Cutoff_Theorem
check leanprover/lean4:v4.19.0 SML_Real_Equality
check leanprover/lean4:v4.19.0 SML_B_Gap_Order
check leanprover/lean4:v4.19.0 SML_B_Prune_Size
check leanprover/lean4:v4.19.0 SML_B_Prune_Anchor
check leanprover/lean4:v4.19.0 SML_C_Obs_Pruning
check leanprover/lean4:v4.19.0 SML_Transition_Open_Problem_Fragments
check leanprover/lean4:v4.25.0 SML_Linear_Proof_Checker
check leanprover/lean4:v4.25.0 SML_Rup_Soundness
check leanprover/lean4:v4.25.0 SML_SMT_Certificate

node smt-proof-boundaries.cjs --lean-replay "$build_dir/SMTReplay.lean"
check leanprover/lean4:v4.25.0 SMTReplay "$build_dir/SMTReplay.lean"
