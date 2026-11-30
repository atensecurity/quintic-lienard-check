# Build and check the Lean formalization in lean/.
# Requires elan (https://github.com/leanprover/elan); the toolchain is pinned by lean/lean-toolchain.

LEAN_DIR := lean
export PATH := $(HOME)/.elan/bin:$(PATH)
LAKE     := cd $(LEAN_DIR) && lake

# Theorems that constitute "the solution". Keep in sync with requiredTargets in lean/scripts/AxiomAudit.lean.
TARGETS ?= Lie5.hasDerivAt_F Lie5.F_ref_factor Lie5.F_ref_sub_H \
           Lie5.exists_balance_parameter Lie5.balance_parameter_unique \
           Lie5.exists_unique_balance_parameter Lie5.barrier_core Lie5.gap_barrier Lie5.exit_gap \
           Lie5.G_yy_nonneg_iff Lie5.G_signs_classical Lie5.G_yy_neg_of_slow_neg \
           Lie5.gap_barrier_example Lie5.linear_ode_exp Lie5.first_variation_bounds \
           Lie5.second_variation Lie5.second_variation_nonneg Lie5.first_variation_eq \
           Lie5.second_variation_eq Lie5.height_map_variation Lie5.lienard_gap_deriv \
           Lie5.lienard_gap_barrier Lie5.lienard_gap_barrier_field Lie5.graph_gap_deriv \
           Lie5.barrier_slope_pos Lie5.gap_graph_exists Lie5.time_param_exists \
           Lie5.graph_slope_bound Lie5.lienard_trajectory_exists Lie5.lienard_trajectory_exists_field \
           Lie5.G_contDiffOn Lie5.classical_height_map_variation Lie5.left_upper_variation_of_flow \
           Lie5.downcrossing Lie5.zero_count_of_deriv_subsingleton Lie5.D_deriv_identity \
           Lie5.at_most_two_zeros Lie5.exists_solution Lie5.lipschitz_dependence \
           Lie5.hasDerivAt_dependence Lie5.hasFDerivAt_of_partials Lie5.contDiffOn_one_of_partials \
           Lie5.flow_C1 Lie5.hasDerivAt_firstVar Lie5.hasDerivAt_rho Lie5.rho'_lipschitz \
           Lie5.abs_rho'_le Lie5.left_upper_variation Lie5.local_two_cycle_bound \
           Lie5.hausdorff_two_cycle_bound Lie5.multiplicity_bound Lie5.hausdorff_of_window Lie5.toClassical Lie5.ofClassical \
           Lie5.isolatedOrbits_encard_le_two Lie5.windowOrbits_encard_le_two_of_isolated

TOOLBIN  = $(shell dirname "$$(cd $(LEAN_DIR) && $(HOME)/.elan/bin/elan which lean)")
NANODA_CFG = $(LEAN_DIR)/.lake/nanoda.json
NANODA_EXP = $(LEAN_DIR)/.lake/Lie5.export

.PHONY: lean-comparator lean-comparator-proved
.PHONY: check verify lean lean-progress lean-cache lean-sorries lean-clean lean-update help \
        lean-sync lean-paranoid lean-scan lean-cleanbuild lean-audit lean-kernel lean-nanoda

help:
	@echo "make verify         reviewer entry point: lean-sync + lean-progress (works while sorry remains; see VERIFY.md)"
	@echo "make lean-sync      text checks: Makefile TARGETS == AxiomAudit targets, all modules imported, versions agree"
	@echo "make check          STRICT: same as make lean (fails until the Lean proof is complete)"
	@echo "make lean           STRICT build: passes only when the whole project has no sorry/error"
	@echo "                    (i.e. only once the conjecture itself is formally proved)"
	@echo "make lean-progress  lenient build: compiles with sorry allowed, then reports proved vs. unproved"
	@echo "make lean-cache     download prebuilt Mathlib oleans (run first on a fresh checkout)"
	@echo "make lean-sorries   list remaining sorry declarations"
	@echo "make lean-paranoid  full independent verification (all of the steps below, in order)"
	@echo "  lean-scan         reject sorry/axiom/native_decide/unsafe/macros/... in source"
	@echo "  lean-cleanbuild   rebuild Lie5 from scratch; fail on any sorry or error"
	@echo "  lean-audit        every Lie5 declaration may use only propext, Classical.choice, Quot.sound"
	@echo "  lean-kernel       leanchecker: replay Lie5 declarations through a fresh Lean kernel"
	@echo "  lean-nanoda       re-check the TARGETS with nanoda, an independent kernel written in Rust"
	@echo "make lean-comparator-proved  Comparator on the theorems proved today (Linux + bubblewrap; should pass)"
	@echo "make lean-comparator         Comparator on the headline theorems (EXPECTED TO FAIL while a sorry remains)"
	@echo "make lean-update    update Mathlib to the latest release (then re-run lean-cache)"
	@echo "make lean-clean     remove Lean build artifacts"

# Reviewer entry point. Does not require a finished proof: it shows exactly what is and is not proved.
verify: lean-sync lean-progress
	@echo ""; echo "verify: done. This is NOT acceptance of a solution; that is make lean-paranoid (see VERIFY.md)."

check: lean  # fails until the Lean proof is complete; use lean-progress meanwhile

# Green only when the formal proof is complete. Until then this fails by design.
lean:
	@# POSIX sh only (GitHub runners use dash): the verdict comes from the log, not from the pipeline's exit status.
	cd $(LEAN_DIR) && { lake build 2>&1 || true; } | grep -v "^info: .*remote URL\|^  old:\|^  new:" | tee .lake/build.log
	@if grep -q "error" $(LEAN_DIR)/.lake/build.log; then echo "lean: FAILED (compile error)"; exit 1; fi
	@if grep -q "sorry" $(LEAN_DIR)/.lake/build.log; then \
	  echo "lean: NOT COMPLETE - the project still depends on sorry (see make lean-progress)"; exit 1; fi
	@echo "lean: ok - complete formal proof, no sorry"

# Compile what exists (sorry allowed) and show the state of play.
lean-progress:
	$(LAKE) build
	@echo ""; echo "Remaining sorry:"; $(MAKE) -s lean-sorries
	@echo ""; echo "Axiom audit (only the sorry-dependent theorems should fail):"; \
	  $(LAKE) env lean scripts/AxiomAudit.lean 2>&1 | grep -v "remote URL\|  old:\|  new:" | tail -5 || true

lean-cache:
	$(LAKE) exe cache get

lean-sorries:
	@grep -rn "sorry" $(LEAN_DIR)/Lie5 $(LEAN_DIR)/Lie5.lean | grep -v "^[^:]*:[0-9]*:\s*\(--\|/-\)" || echo "no sorry"

# ---- Paranoid verification -------------------------------------------------------------------
# A solution is accepted only if ALL of these pass. Each step guards against a different failure:
#   scan        -> source-level tricks (axiom, sorry, native_decide, unsafe, custom elaborators, ...)
#   cleanbuild  -> stale oleans; the compiler reporting sorry/errors
#   audit       -> any declaration (incl. helper lemmas) relying on a non-standard axiom
#   kernel      -> bugs/bypasses in the elaborator: oleans are replayed through the Lean kernel
#   nanoda      -> bugs in Lean's own kernel: an independent implementation re-checks the proofs
lean-paranoid: lean-sync lean-scan lean-cleanbuild lean-audit lean-kernel lean-nanoda
	@echo ""
	@echo "PARANOID: all checks passed for: $(TARGETS)"

# Consistency of the verification setup itself (pure text checks, no build).
lean-sync:
	@sh $(LEAN_DIR)/scripts/check_sync.sh

lean-scan:
	cd $(LEAN_DIR) && ./scripts/scan_source.sh Lie5 Lie5.lean

lean-cleanbuild:
	rm -rf $(LEAN_DIR)/.lake/build
	cd $(LEAN_DIR) && lake build 2>&1 | grep -v "^info: .*remote URL\|^  old:\|^  new:" | tee .lake/build.log
	@if grep -qi "sorry\|error" $(LEAN_DIR)/.lake/build.log; then \
	  echo "lean-cleanbuild: FAILED (sorry or error in build log)"; exit 1; fi
	@echo "lean-cleanbuild: ok"

lean-audit:
	$(LAKE) env lean scripts/AxiomAudit.lean

lean-kernel:
	cd $(LEAN_DIR) && lake env "$(TOOLBIN)/leanchecker" --verbose Lie5
	@echo "lean-kernel: ok"

lean-nanoda:
	cd $(LEAN_DIR) && lake env "$(TOOLBIN)/leanexport" Lie5 -- $(TARGETS) > .lake/Lie5.export
	@printf '{"export_file_path":"%s","use_stdin":false,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"print_success_message":true}\n' \
	  "$(abspath $(NANODA_EXP))" > $(NANODA_CFG)
	"$(TOOLBIN)/nanoda_bin" $(NANODA_CFG)
	@echo "lean-nanoda: ok"

# ---- Comparator (statement pinning) ------------------------------------------------------------
# `lake comparator` (built into Lean >= 4.35) checks that each named theorem in the solution module (Lie5) proves the
# SAME statement as in the challenge module (lean/Challenge.lean: definitions + statements with sorry, the file a
# reviewer reads), uses only the permitted axioms, and is accepted by the kernel. It builds inside a bubblewrap
# sandbox, so it needs Linux with `bwrap`; on macOS use CI. `--paranoid` also runs lean4lean, nanoda and others.
#   lean-comparator-proved : theorems that are fully proved today (lean/comparator-proved.json). Should pass.
#   lean-comparator        : the headline theorems (lean/comparator.json). Fails while any of them depends on sorry,
#                            by design, exactly like `make lean`. Do not weaken it.
COMPARATOR_FLAGS ?= --paranoid

lean-comparator-proved:
	@test -f $(LEAN_DIR)/comparator-proved.json || { echo "lean-comparator-proved: $(LEAN_DIR)/comparator-proved.json not found"; exit 1; }
	@command -v bwrap >/dev/null 2>&1 || { echo "lean-comparator-proved: needs Linux with bubblewrap (bwrap); run it in CI"; exit 1; }
	$(LAKE) comparator --config comparator-proved.json $(COMPARATOR_FLAGS)
	@echo "lean-comparator-proved: ok"

lean-comparator:
	@test -f $(LEAN_DIR)/comparator.json || { echo "lean-comparator: $(LEAN_DIR)/comparator.json not found"; exit 1; }
	@command -v bwrap >/dev/null 2>&1 || { echo "lean-comparator: needs Linux with bubblewrap (bwrap); run it in CI"; exit 1; }
	$(LAKE) comparator --config comparator.json $(COMPARATOR_FLAGS)
	@echo "lean-comparator: ok - the headline theorems prove the challenge statements"

lean-update:
	$(LAKE) update

lean-clean:
	$(LAKE) clean
