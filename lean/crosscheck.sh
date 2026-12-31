#!/usr/bin/env bash
# Independent second kernel check. Run after build.sh. Exports the main theorems
# and unfolded audit checks with leanexport and checks the export with nanoda_bin,
# permitting only the three standard axioms.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
TOOLCHAIN="leanprover--lean4---v4.37.1"
if [ -z "${LEAN_BIN:-}" ]; then
  for h in "${ELAN_HOME:-}" "$HOME/.local/share/left-to-solve/elan"; do
    if [ -n "$h" ] && [ -x "$h/toolchains/$TOOLCHAIN/bin/lean" ]; then LEAN_BIN="$h/toolchains/$TOOLCHAIN/bin"; break; fi
  done
fi
export PATH="${LEAN_BIN:+$LEAN_BIN:}$PATH"
export LEAN_PATH="$PWD/.build"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
leanexport AuditBrandtK5 -- \
  BrandtK5.tf_list_lemma \
  BrandtK5.tf_eligible_pair \
  BrandtK5.anti7_excluded \
  BrandtK5.red_triangle_free \
  BrandtK5.rank3_weighted \
  BrandtK5.Uset_indep \
  BrandtK5.not_three_bad \
  BrandtK5.not_four_bad \
  BrandtK5.badCount_le_two \
  BrandtK5.red_k4_free \
  BrandtK5.K4Part_sharp \
  BrandtK5.brandt_k5_weighted \
  BrandtK5.brandt_k5_M3 \
  BrandtK5.brandt_k5 \
  AuditBrandtK5.audit_brandt_k5_unfolded \
  AuditBrandtK5.audit_brandt_k5_weighted_unfolded \
  AuditBrandtK5.audit_brandt_k5_M3_unfolded \
  AuditBrandtK5.audit_K4Part_sharp_unfolded \
  AuditBrandtK5.audit_K4_sharp \
  AuditBrandtK5.audit_rank3_weighted_unfolded \
  AuditBrandtK5.audit_tf_eligible_pair > "$TMP/export"
cat > "$TMP/config.json" <<JSON
{ "export_file_path": "$TMP/export", "use_stdin": false, "num_threads": 4,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "pp_declars": ["BrandtK5.brandt_k5", "BrandtK5.brandt_k5_weighted", "BrandtK5.K4Part_sharp", "AuditBrandtK5.audit_brandt_k5_unfolded"],
  "pp_to_stdout": true, "print_success_message": true }
JSON
nanoda_bin "$TMP/config.json"
