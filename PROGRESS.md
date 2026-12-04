# FinalityCheck Progress

Current Phase: **Phase 2 — Ablation** (Phase 1 Calibration complete)

## Phase Checklist

- [x] **Phase 0: Smallest model** (`spec/Phase0.tla`, `spec/Phase0.cfg`)
  - [x] Create `spec/Phase0.tla` and `spec/Phase0.cfg` from Appendix A
  - [x] Create `docs/ASSUMPTIONS.md` and `docs/OPEN_QUESTIONS.md`
  - [x] Run TLC (`TLC2 Version 2.19`) and verify `R1` is violated with the 6-state trace (`Init`, `Allocate(r1,p1)`, `Submit(w1,p1)`, `Cancel(r1)`, `Allocate(r2,p1)`, `Complete(op 1)`). 25 distinct states found, depth 6.
- [x] **Phase 1: Calibration** (`PreFix`, `PostFix`, G0–G5, `T-TLC-2`, `T-TLC-3`)
  - [x] Create `spec/vocab.yaml` (single vocabulary for actions, events, fields, states, policies)
  - [x] Create `spec/FinalityCheck.tla` and golden configs `spec/G0.cfg`–`spec/G5.cfg`
  - [x] Run `T-TLC-1` (G0–G5 with `-deadlock`):
    - `G0`: `R2` violated (depth 3); `R1` violated (5 steps, 47 distinct states)
    - `G1`: No violation within bounds (333 distinct states, depth 17)
    - `G2`: `R2` violated (depth 9); `R1` violated (8 steps, 1,780 distinct states)
    - `G3a`: `R2` violated (depth 12); `R1` violated (11 steps, 6,470 distinct states)
    - `G3b`: No violation within bounds (1,161,277 distinct states, depth 25)
    - `G4a`: `R2` violated (depth 13); `R1` violated (13 steps, 18,694 distinct states)
    - `G4b`: No violation within bounds (2,716,657 distinct states, depth 27)
    - `G5`: `R2` violated (depth 8); `R1` violated (9 steps, 474 distinct states)
  - [x] Run `T-TLC-2`: All 4 invariants (`R1`, `R2`, `C1`, `R3`) violated by deliberately broken variants (`G0`, `VarC1`, `VarR3`)
  - [x] Run `T-TLC-3`: All 15 actions in catalogue reached with non-zero coverage (4,735 distinct states, 01s)
- [ ] **Phase 2: Ablation** (Mutants M1–M8, necessity matrix)
- [ ] **Phase 3: Timeout region** (Env modules, parameter sweep, safe-region map)
- [ ] **Phase 4: Simulator and conformance** (`schema`, `sim`, `policy`, `conform`, `T-SCH`, `T-SIM`, `T-POL`, `T-CONF`)
- [ ] **Phase 5: Monitor, minimiser, explorers** (`T-MON`, `T-MIN`, `T-EXP`)
- [ ] **Phase 6: Capacity and escalation** (`P4`, `P5`, analytic vs simulated capacity)
- [ ] **Phase 7: Packaging** (Container, `make reproduce`, `T-DEP`, `T-REPRO`)
