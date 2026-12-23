# Distinct consecutive sums of permutations

Companion manuscripts, Lean 4 formalisations, exact certificates, and independent verification scripts by Kartik Jitendar Addanki (2026) for Erdős Problem #34 (and related notes on Erdős Problem #170).

- **Main paper & supplement (`paper/`):** *Distinct consecutive sums of permutations* — Zenodo DOI [`10.5281/zenodo.25547642`](https://doi.org/10.5281/zenodo.25547642)
- **Companion minimum paper (`paper_min/`):** *Permutations with few distinct consecutive sums* — Zenodo DOI [`10.5281/zenodo.25547817`](https://doi.org/10.5281/zenodo.25547817)
- **Software & data archive:** Zenodo DOI [`10.5281/zenodo.25547822`](https://doi.org/10.5281/zenodo.25547822) (matches the code/data snapshot in this repository without `paper/` and `paper_min/`)

## Licenses

- **Code, build scripts, and Lean 4 formalisations:** Apache License 2.0 (`LICENSE-APACHE-2.0`).
- **Manuscripts, documentation, verification logs, and data tables:** Creative Commons Attribution 4.0 International (`LICENSE-CC-BY-4.0`).

## Repository Layout

| Path | Contents |
|---|---|
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.37.0`). |
| `build.sh` | Reproducible build script for `lean/` and the stdlib-only checks in `certificates/checks/`. |
| `lean/` | 128 core `Init`-only Lean 4 modules (zero external dependencies, no `sorry`, no `native_decide`, no custom axioms). |
| `lean_mathlib/` | Companion 5-module Mathlib 4 subpackage (`Erdos34Mathlib/`, source-audited separately from the `Init`-only build). |
| `standalone_lean/` | Standalone Lean files cited in the papers (`PaperLemmas.lean`, `OddPerfectWitnesses.lean`, `LowerBoundFamily.lean`) and their compile/axiom outputs. |
| `certificates/` | Upper-bound and fixed-parity cover certificates (`cert_C_6d_3neg.json`, `cert_P2_53_4d_2neg.json`), C generators, exact Lean generator (`gen_end2end_lean.py`), floating-point re-evaluators, and `checks/` (113 exact-arithmetic verification scripts and logs). |
| `data_and_checks/` | Exact-arithmetic Python/C verification scripts, small-value tables, arrangement inputs, and logs (`verify_sec2`–`verify_sec6`, `lower_method/`, `min_sets/`, `prime_ap_readings.py`, `verify_relax170_witnesses.py`, `synthesis/`, `sequences/`, `warp_modluck/`, and zero-dependency offline `rust_cells_pkg/`). |
| `build_logs/` | Clean Lean `v4.37.0` build summaries and `#print axioms` verification logs (`build_summary.txt`, `axioms.txt`, `blueprint_v2_build.txt`, `blueprint_v2_axioms.txt`, `README.md`). |
| `paper/` | LaTeX source, figures, bibliography, standalone `build.sh`, and compiled PDFs for *Distinct consecutive sums of permutations* and its supplement (added in release `v1.0.0`). |
| `paper_min/` | LaTeX source, figures, bibliography, standalone `build.sh`, and compiled PDF for *Permutations with few distinct consecutive sums* (added in release `v1.0.0`). |
| `SHA256SUMS` | SHA-256 checksums for every file in the code/data deposit (`10.5281/zenodo.25547822`). |

## Build and Verification

### 1. Lean 4 (`v4.37.0`) proofs

```sh
# From repository root with Lean 4 v4.37.0 on PATH (some certificate modules need > 4 GB RAM; build.sh passes -M 8000):
bash build.sh

# Standalone files cited in the papers (against .build/ produced above):
LEAN_PATH=.build lean -o .build/PaperLemmas.olean standalone_lean/PaperLemmas.lean
LEAN_PATH=.build lean standalone_lean/OddPerfectWitnesses.lean
LEAN_PATH=.build lean standalone_lean/LowerBoundFamily.lean
```

### 2. Independent exact-arithmetic checks (`python3 -I`, stdlib only)

```sh
python3 -I data_and_checks/verify_relax170_witnesses.py --lean-dir lean
python3 -I data_and_checks/prime_ap_readings.py
python3 -I data_and_checks/every_size_design.py
python3 -I data_and_checks/verify_sec4.py
(cd data_and_checks/min_sets && sh run_all.sh)
(cd data_and_checks/lower_method && sh run_all.sh)
python3 -I data_and_checks/verify_odd_perfect.py

# Re-evaluate upper-bound and fixed-parity Lean certificates in exact integer arithmetic:
python3 -I certificates/gen_end2end_lean.py --mode all --json certificates/cert_C_6d_3neg.json --out /tmp/all_upper_out --u-num 4378500 --kS 6 --kN 12 --max-lvl 6 --chunk-size 10 --split-parts 4
python3 -I certificates/gen_end2end_lean.py --mode 53 --json certificates/cert_P2_53_4d_2neg.json --out /tmp/five_three_out --u-num 4358500 --chunk-size 10
```

### 3. Exact C, Rust, LaTeX, and checksum verification

```sh
cc -O2 -o small_values data_and_checks/small_values.c && ./small_values 1 10
cc -O2 -pthread -o warp_engine data_and_checks/warp_modluck/warp_engine.c
(cd data_and_checks/rust_cells_pkg/rust_cells && cargo build --release && cargo test --release)

# Rebuild companion papers (present at release tag v1.0.0):
(cd paper && sh build.sh)
(cd paper_min && sh build.sh)

# Verify SHA-256 manifest (code/data snapshot):
sha256sum -c SHA256SUMS
```

## Provenance and Use of AI

Search programs (`e34_gen_certs_cd.c`, `e34_gen_parity_certs.c`, `odd_perfect.c`, `digit_automaton_search.py`, and the search mode of `e34cells`) are included for provenance only and are not trusted in any proof. AI systems (Anthropic Claude Fable 5.2 and earlier Anthropic Claude agents, Google Gemini 4 Neon, Google Gemini 4 Carbon) assisted with searching, drafting, Lean 4 formalisations, and verification scripts as disclosed in the accompanying preprints; AI systems are not authors.
