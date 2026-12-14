import imbrie.SJWitness

/-!
# I1NVReg · the register of the rule's run at `SJ.parP1`, PX clocks 0 and 1, by evaluation
(worker T10, round `i1c`; log `imbrie/I1NV_log.md`)

The register side of the birth of `I1NV.lean`. `PP.strongRegLog` at the integer configurations of
`parP1` (`a_pre = 3`, `a_0 = 4`, `a_1 = 6`, `K_0 = 7`, `D_0 = 25`, `A = 60000`, `p = 3/2`):
`cfgJ0 = RS.cfg parP1 0` (`a = 3`, `b = 4`, collar `21`, span `75`) and `cfgJ1 = RS.cfg parP1 1`
(`a = 4`, `b = 6`, collar `28`, span `100`) (`cfg_zero`, `cfg_one`; `sep` is never evaluated on the
registers below: no second object, no core).

* `startReg_step`: the prefix's register step (`SB.startReg`: G1 with requirement `a_0 = 4`, G2, nothing
  eligible at `a_pre = 3`) with one nonzero seed on `[0,0]` and any zero seeds: the register
  `([([0,0], 4)], no core, no cell)`, no event.
* **`step1_birth`**: the register step of PX clock 1 on that register with no seed, any guard map `g` and
  any gate `gt` with `gt [0,0] [-28,28] = true`: the log is the single birth `([0,0], [-28,28], g [-28,28])`
  (G3: the object is eligible, mass `4 ≤ a = 4`; phase C: the candidate is the collar `[-28,28]`; no stop,
  no pair; the gate passes; G6 commits), the core `([-28,28], 4, g [-28,28])` and its cell enter, the
  waiting object leaves.
* **`step1_raise`**: the same with `gt [0,0] [-28,28] = false`: one raise, the object stays with `ν = 6`.

Method: `rfl` (kernel evaluation of `PP.strongRegLog`, as `RSInstance.step1_birth`), with the gate put
in a form whose value at `([0,0], [-28,28])` the kernel computes (`gateT`, `gateF`) and the origins and
the guard left abstract. Paper counterpart: `rule_spec.md` 1.5 (G1–G7); `i1z_legal_run.md` sample M1.
-/

set_option autoImplicit false

noncomputable section
open PX PX.RP.NVP

namespace I1NVReg
open PP

def I00 : Iv := ⟨0, 0, le_rfl⟩
def B28 : Iv := ⟨-28, 28, by norm_num⟩

/-- The integer configuration of PX clock `0` at `parP1` (`a = 3`, `b = 4`, collar `21`, span `75`). -/
def cfgJ0 : StepCfg := ⟨3, 4, fun t => ⌊parP1.A * (t : ℝ) ^ parP1.p⌋₊, 21, 75⟩
/-- PX clock `1` (`a = 4`, `b = 6`, collar `28`, span `100`). -/
def cfgJ1 : StepCfg := ⟨4, 6, fun t => ⌊parP1.A * (t : ℝ) ^ parP1.p⌋₊, 28, 100⟩

theorem cfg_zero : RS.cfg parP1 0 = cfgJ0 := by
  have h0 : aP 0 = 3 := rfl
  have h1 : aP 1 = 4 := PX.SB.aP_one
  have hc : ⌈(7 : ℝ) * ((3 : ℕ) : ℝ)⌉₊ = 21 := by norm_num
  have hs : ⌊(25 : ℝ) * ((3 : ℕ) : ℝ)⌋₊ = 75 := by norm_num
  show StepCfg.mk (aP 0) (aP (0 + 1)) _ ⌈(7 : ℝ) * ((aP 0 : ℕ) : ℝ)⌉₊ ⌊(25 : ℝ) * ((aP 0 : ℕ) : ℝ)⌋₊ = _
  rw [h0, h1, hc, hs]
  rfl

theorem cfg_one : RS.cfg parP1 1 = cfgJ1 := by
  have h1 : aP 1 = 4 := PX.SB.aP_one
  have h2 : aP 2 = 6 := PX.SJ.aP_two
  have hc : ⌈(7 : ℝ) * ((4 : ℕ) : ℝ)⌉₊ = 28 := by norm_num
  have hs : ⌊(25 : ℝ) * ((4 : ℕ) : ℝ)⌋₊ = 100 := by norm_num
  show StepCfg.mk (aP 1) (aP (1 + 1)) _ ⌈(7 : ℝ) * ((aP 1 : ℕ) : ℝ)⌉₊ ⌊(25 : ℝ) * ((aP 1 : ℕ) : ℝ)⌋₊ = _
  rw [h1, h2, hc, hs]
  rfl

/-- G1 on the empty register with one nonzero seed on `[0,0]` and zero seeds: one waiting object. -/
theorem g1_one (c : StepCfg) (s0 : Seed) (rest : List Seed) (hs0 : s0.iv = I00) (hnz : s0.nz = true)
    (hrest : ∀ s ∈ rest, s.nz = false) :
    RS.emptyReg.g1 c (s0 :: rest) =
      ⟨[⟨I00, c.b⟩], [], [], (s0 :: rest).map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : Origin))⟩ := by
  have hf : (s0 :: rest).filter (fun s => s.nz) = [s0] := by
    rw [List.filter_cons_of_pos (by simpa using hnz)]
    rw [List.filter_eq_nil_iff.2 (fun s hs => by simp [hrest s hs])]
  unfold Reg.g1
  rw [hf]
  simp only [List.map_cons, List.map_nil]
  rw [hs0]
  rfl

/-- **The prefix's register step** (`SB.startReg` at `parP1`): one waiting object `([0,0], a_0 = 4)`,
no core, no cell, no event (nothing is eligible at `a_pre = 3`). -/
theorem startReg_step (g : Iv → Iv) (gt : Iv → Iv → Bool) (s0 : Seed) (rest : List Seed)
    (hs0 : s0.iv = I00) (hnz : s0.nz = true) (hrest : ∀ s ∈ rest, s.nz = false) :
    strongRegLog cfgJ0 ⟨s0 :: rest, g, gt⟩ RS.emptyReg =
      (⟨[⟨I00, 4⟩], [], [], (s0 :: rest).map (fun s => (⟨s.iv, s.n, true, s.nz⟩ : Origin))⟩, []) := by
  unfold strongRegLog strongRegResult
  dsimp only
  rw [g1_one cfgJ0 s0 rest hs0 hnz hrest]
  rfl

/-- The gate in a form the kernel evaluates at `([0,0], [-28,28])`. -/
def gateT (gt : Iv → Iv → Bool) : Iv → Iv → Bool := fun C B => decide (C = I00 ∧ B = B28) || gt C B
def gateF (gt : Iv → Iv → Bool) : Iv → Iv → Bool := fun C B => !decide (C = I00 ∧ B = B28) && gt C B

private theorem preimage_I00_28 : preimage [] I00 28 = B28 := by decide
private theorem qcount_B28 : qcount [] B28 = 57 := by decide

private theorem cand_I00 (os : List Origin) :
    (⟨[⟨I00, 4⟩], [], [], os⟩ : Reg).cand cfgJ1 I00 = .ok B28 := by
  unfold Reg.cand
  dsimp only [cfgJ1]
  rw [preimage_I00_28]
  unfold Reg.closureLoop
  dsimp only
  rw [qcount_B28]
  rfl

private theorem round_I00 (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin) :
    (⟨[⟨I00, 4⟩], [], [], os⟩ : Reg).round cfgJ1 ⟨[], g, gt⟩ =
      if !gt I00 B28 then .next ⟨[⟨I00, 6⟩], [], [], os⟩ (.raise I00)
      else .done ⟨[], [⟨B28, 4, g B28⟩], [g B28],
        os.map (fun (o : Origin) => if o.iv.Sub I00 then { o with live := false } else o)⟩
        [Event.birth I00 B28 (g B28)] := by
  unfold Reg.round
  have hel : (⟨[⟨I00, 4⟩], [], [], os⟩ : Reg).eligible cfgJ1 = [⟨I00, 4⟩] := rfl
  rw [hel]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Reg.scanC, cand_I00,
    List.reverse_cons, List.reverse_nil, List.nil_append, Reg.pairStop, List.find?_nil,
    List.find?_cons]
  cases h : gt I00 B28 <;> rfl

private theorem strongRegLog_birth (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin)
    (h : gt I00 B28 = true) :
    strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩ =
      (⟨[], [⟨B28, 4, g B28⟩], [g B28],
        (os ++ []).map (fun (o : Origin) => if o.iv.Sub I00 then { o with live := false } else o)⟩,
        [Event.birth I00 B28 (g B28)]) := by
  unfold strongRegLog strongRegResult
  have hg1 : (⟨[⟨I00, 4⟩], [], [], os⟩ : Reg).g1 cfgJ1 [] = ⟨[⟨I00, 4⟩], [], [], os ++ []⟩ := rfl
  rw [hg1]
  have hf : fuelBound (⟨[⟨I00, 4⟩], [], [], os ++ []⟩ : Reg).opCount = 4 := rfl
  rw [hf]
  simp only [runFuel]
  have hc : (⟨[⟨I00, 4⟩], [], [], os ++ []⟩ : Reg).coalesce cfgJ1
      (⟨[⟨I00, 4⟩], [], [], os ++ []⟩ : Reg).opCount = some (⟨[⟨I00, 4⟩], [], [], os ++ []⟩, []) := rfl
  rw [hc]; dsimp only; rw [round_I00, h]
  rfl

private theorem strongRegLog_raise (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin)
    (h : gt I00 B28 = false) :
    strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩ =
      (⟨[⟨I00, 6⟩], [], [], os ++ []⟩, [Event.raise I00]) := by
  unfold strongRegLog strongRegResult
  have hg1 : (⟨[⟨I00, 4⟩], [], [], os⟩ : Reg).g1 cfgJ1 [] = ⟨[⟨I00, 4⟩], [], [], os ++ []⟩ := rfl
  rw [hg1]
  have hf : fuelBound (⟨[⟨I00, 4⟩], [], [], os ++ []⟩ : Reg).opCount = 4 := rfl
  rw [hf]
  simp only [runFuel]
  have hc1 : (⟨[⟨I00, 4⟩], [], [], os ++ []⟩ : Reg).coalesce cfgJ1
      (⟨[⟨I00, 4⟩], [], [], os ++ []⟩ : Reg).opCount = some (⟨[⟨I00, 4⟩], [], [], os ++ []⟩, []) := rfl
  rw [hc1]; dsimp only; rw [round_I00, h]
  simp only [Bool.not_false, ↓reduceIte, List.nil_append]
  have hc2 : (⟨[⟨I00, 6⟩], [], [], os ++ []⟩ : Reg).coalesce cfgJ1
      (⟨[⟨I00, 6⟩], [], [], os ++ []⟩ : Reg).opCount = some (⟨[⟨I00, 6⟩], [], [], os ++ []⟩, []) := rfl
  have hr2 : (⟨[⟨I00, 6⟩], [], [], os ++ []⟩ : Reg).round cfgJ1 ⟨[], g, gt⟩ =
      .done ⟨[⟨I00, 6⟩], [], [], os ++ []⟩ [] := rfl
  rw [hc2]; dsimp only; rw [hr2]
  rfl

theorem step1_birthT (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin) :
    (strongRegLog cfgJ1 ⟨[], g, gateT gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).2 = [Event.birth I00 B28 (g B28)] := by
  rw [strongRegLog_birth g (gateT gt) os (by simp [gateT])]

theorem step1_birthT_reg (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin) :
    (strongRegLog cfgJ1 ⟨[], g, gateT gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.waiting = [] ∧
    (strongRegLog cfgJ1 ⟨[], g, gateT gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cores = [⟨B28, 4, g B28⟩] ∧
    (strongRegLog cfgJ1 ⟨[], g, gateT gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cells = [g B28] := by
  rw [strongRegLog_birth g (gateT gt) os (by simp [gateT])]
  exact ⟨rfl, rfl, rfl⟩

theorem step1_raiseF (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin) :
    (strongRegLog cfgJ1 ⟨[], g, gateF gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).2 = [Event.raise I00] ∧
    (strongRegLog cfgJ1 ⟨[], g, gateF gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.waiting = [⟨I00, 6⟩] ∧
    (strongRegLog cfgJ1 ⟨[], g, gateF gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cores = [] ∧
    (strongRegLog cfgJ1 ⟨[], g, gateF gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cells = [] := by
  rw [strongRegLog_raise g (gateF gt) os (by simp [gateF])]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem gateT_eq (gt : Iv → Iv → Bool) (h : gt I00 B28 = true) : gateT gt = gt := by
  funext C B
  by_cases hc : C = I00 ∧ B = B28
  · obtain ⟨rfl, rfl⟩ := hc; simp [gateT, h]
  · simp [gateT, hc]

theorem gateF_eq (gt : Iv → Iv → Bool) (h : gt I00 B28 = false) : gateF gt = gt := by
  funext C B
  by_cases hc : C = I00 ∧ B = B28
  · obtain ⟨rfl, rfl⟩ := hc; simp [gateF, h]
  · simp [gateF, hc]

/-- **The register step at PX clock 1 with a gate that passes at `([0,0], [-28,28])`**: one birth. -/
theorem step1_birth (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin) (h : gt I00 B28 = true) :
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).2 = [Event.birth I00 B28 (g B28)] ∧
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.waiting = [] ∧
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cores = [⟨B28, 4, g B28⟩] ∧
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cells = [g B28] := by
  rw [← gateT_eq gt h]
  exact ⟨step1_birthT g gt os, step1_birthT_reg g gt os⟩

/-- **The register step at PX clock 1 with a gate that fails at `([0,0], [-28,28])`**: one raise,
the waiting object stays with requirement `b = 6`. -/
theorem step1_raise (g : Iv → Iv) (gt : Iv → Iv → Bool) (os : List Origin) (h : gt I00 B28 = false) :
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).2 = [Event.raise I00] ∧
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.waiting = [⟨I00, 6⟩] ∧
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cores = [] ∧
    (strongRegLog cfgJ1 ⟨[], g, gt⟩ ⟨[⟨I00, 4⟩], [], [], os⟩).1.cells = [] := by
  rw [← gateF_eq gt h]
  exact step1_raiseF g gt os

end I1NVReg
