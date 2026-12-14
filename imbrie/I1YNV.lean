import imbrie.I1ZInvInst
import imbrie.I1YRoster
import imbrie.I1YDefs
import imbrie.I1YInvPJ
import imbrie.I1YP2Z
import imbrie.I1YInst

/-! # I1YNV · non-vacuity with a hard site, at `SJ.PJ` (stage Y-4)

Round `i1c`, worker Z2. Log `I1Y_log.md` §4.

* **`startY_inv_PJ`**: at `SJ.PJ` every hypothesis of `I1YInvB.startY_inv` is proved at **every
  unit-box sample** (any volume, offset, plus label): `SB.Hyp` from `SJ.legal_params`, P2 (M) from
  `SB.Hyp` (`I1YP2.p2mY_of_hyp`), the inventory from (C-pre) at `PJ` (`I1YInvPJ.invRY_PJ`).
* **`nv_hard`**: the one-site sample `ωhard` (`Γ_0 = 1`, `h = J = 0`; `I1ZInvInst`) has a **hard site**
  (`mask nJ ωhard 0 = true`); there the start with the paper's roster has a live ordinary name
  (grade 4, weight 1), a live positive atom (grade 2, weight 1), and a live origin (the stage-1 residual
  of the letter, `R_ℓ = (1 − χ(0))γΓ_0X_0 = γX_0`) that is **nonzero at creation** (`nz = true`), so the
  clauses (O) and (OCoh) of the start invariant are about a nonzero origin, and the register has a
  waiting object. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1YNV

open MBL ImbrieModel PX PX.RP.NVP PX.SB
  I1ZInvInst I1YRoster I1YDefs I1YP2Z I1YInvPJ I1YInst
open Birth.Stage (Numerics Cutoff)

/-! ## Every unit-box sample at `SJ.PJ` -/

/-- **The start invariant at `SJ.PJ`**, every unit-box sample, volume, offset, plus label. -/
theorem startY_inv_PJ {ω : Disorder} (hω : AJGood.UnitBox ω) (o : ℤ) (L : ℕ) (plus : Config L) :
    RP.StartInv SJ.PJ ω o parP1 (startY SJ.PJ SJ.nJ ω o L parP1 plus)
      (startReg SJ.PJ SJ.nJ ω o L parP1) :=
  startY_inv_hyp (SJ.legal_params ω hω).1 (invRY_PJ ω o L)

/-! ## The hard one-site sample -/

theorem mask_hardJ : mask SJ.nJ ωhard 0 = true := by
  unfold mask Birth.Stage.hardMask
  have : SJ.nJ.τ0 = 1 / 2 := rfl
  rw [this]
  have h : transverse ωhard 0 = 1 := rfl
  simp only [h]
  norm_num

theorem K_PJ : K SJ.PJ = 3 := by show aP 1 - 1 = 3; rw [aP_one]

theorem sOutY_hardJ : sOutY SJ.PJ SJ.nJ ωhard 0 1 = yRun 3 (fun _ => true) 0 1 3 := by
  show yRun (K SJ.PJ) (mask SJ.nJ ωhard) 0 1 (K SJ.PJ) = _
  rw [K_PJ]
  apply yRun_congr
  intro i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simpa using mask_hardJ

theorem sOrigsY_hardJ : sOrigsY SJ.PJ SJ.nJ ωhard 0 1 = yPrun 3 (fun _ => true) 0 1 3 := by
  show yPrun (K SJ.PJ) (mask SJ.nJ ωhard) 0 1 (K SJ.PJ) = _
  rw [K_PJ]
  apply yPrun_congr
  intro i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simpa using mask_hardJ

/-- The paper's roster at one hard site after three stages (`decide +kernel`): the first
diagonal records (the dead diagonal part of the letter, the live `D_2`), the first origin (the
stage-1 residual of the letter, grade 1, weight 1). -/
theorem ydiag_hard : ((yRun 3 (fun _ => true) 0 1 3).diagonal.take 2).map
    (fun x => (x.deg, x.visit.lo, x.wt)) = [(1, 0, 0), (2, 0, 1)] := by
  decide +kernel

theorem yprun_head : ((yPrun 3 (fun _ => true) 0 1 3).take 1).map
    (fun r => (r.born, r.seed.deg, r.seed.visit.lo, r.seed.wt)) = [(1, 1, 0, 1)] := by
  decide +kernel

/-! ## The stage-1 residual of the letter is nonzero at `ωhard` -/

theorem prun_one (χ : Cutoff) (n : Numerics) (N : ℕ) (mask' : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (hm : mask' 0 = true) :
    (prun χ n N mask' γ ω 0 1 1).map POrig.seed =
      [Prefix.residual χ n ω 0 (Prefix.offPart (Prefix.leaf γ ω 0 0))] := by
  have h0 : (Prefix.leaves γ ω 0 1).filter (fun x => mask' (0 + x.visit.lo)) =
      [Prefix.leaf γ ω 0 0] := by
    simp [Prefix.leaves, Prefix.leaf, Birth.Geometry.Ival.point, hm, List.ofFn_succ]
  have h1 : (Prefix.leaves γ ω 0 1).filter (fun x => !mask' (0 + x.visit.lo)) = [] := by
    simp [Prefix.leaves, Prefix.leaf, Birth.Geometry.Ival.point, hm, List.ofFn_succ]
  rw [show prun χ n N mask' γ ω 0 1 1 = pstep χ n ω 0 1 (Prefix.run χ n N mask' γ ω 0 1 0)
    (prun χ n N mask' γ ω 0 1 0) from rfl]
  unfold pstep
  rw [show prun χ n N mask' γ ω 0 1 0 = pinit mask' γ ω 0 1 from rfl]
  unfold pinit
  rw [h1]
  simp only [List.map_nil, List.nil_append, List.map_map]
  rw [show (Prefix.run χ n N mask' γ ω 0 1 0).regular =
    (Prefix.leaves γ ω 0 1).filter (fun x => mask' (0 + x.visit.lo)) from rfl, h0]
  simp [Prefix.select, Prefix.leaf]

/-- The first origin of the prefix at a hard one-site box is the stage-1 residual of the letter, at
every stage `≥ 1` (old origins are rotated, their records kept). -/
theorem prun_head (χ : Cutoff) (n : Numerics) (N : ℕ) (mask' : ℤ → Bool) (γ : ℝ) (ω : Disorder)
    (hm : mask' 0 = true) (k : ℕ) :
    ((prun χ n N mask' γ ω 0 1 (k + 1)).map POrig.seed).head? =
      some (Prefix.residual χ n ω 0 (Prefix.offPart (Prefix.leaf γ ω 0 0))) := by
  induction k with
  | zero => rw [prun_one χ n N mask' γ ω hm]; rfl
  | succ k ih =>
    rw [show prun χ n N mask' γ ω 0 1 (k + 2) = pstep χ n ω 0 (k + 2)
      (Prefix.run χ n N mask' γ ω 0 1 (k + 1)) (prun χ n N mask' γ ω 0 1 (k + 1)) from rfl]
    unfold pstep
    rw [List.map_append, List.map_map, List.head?_append]
    set gs := Prefix.generators χ n ω 0 (k + 2) (Prefix.run χ n N mask' γ ω 0 1 (k + 1)) with hgs
    have e : (POrig.seed ∘ fun p : POrig 1 => { p with fam := p.fam.rotate gs }) = POrig.seed := rfl
    rw [e, ih]
    rfl

/-- **The stage-1 residual of the letter is nonzero at `ωhard`**: the gap is `0` (no field, no bond),
so `χ(0) = 0` and `R = γ Γ_0 X_0 = γ X_0`. -/
theorem residual_hard_ne :
    (Prefix.residual SJ.PJ.χ SJ.nJ ωhard 0
      (Prefix.offPart (Prefix.leaf SJ.PJ.γ ωhard 0 (0 : Fin 1)))).value ≠ 0 := by
  intro h
  have hγ : 0 < SJ.PJ.γ := by unfold Params.γ; exact Real.rpow_pos_of_pos SJ.εJ_pos _
  have hent := congrFun (congrFun h (0 : Config 1))
    ((0 : Config 1) + (Prefix.residual SJ.PJ.χ SJ.nJ ωhard 0
      (Prefix.offPart (Prefix.leaf SJ.PJ.γ ωhard 0 (0 : Fin 1)))).flip)
  simp only [Prefix.Term.value, GraphRotation.op, ↓reduceIte, Matrix.zero_apply] at hent
  rw [Prefix.residual_filter] at hent
  have hgap : Prefix.gap ωhard 0 (Prefix.offPart (Prefix.leaf SJ.PJ.γ ωhard 0 (0 : Fin 1)))
      (0 : Config 1) = 0 := by
    simp [Prefix.gap, bareEnergy, field, bond, ωhard]
  rw [hgap, zero_div, SJ.PJ.χ.zero 0 (by norm_num), sub_zero, one_mul] at hent
  have hrow : (Prefix.offPart (Prefix.leaf SJ.PJ.γ ωhard 0 (0 : Fin 1))).row 0 = SJ.PJ.γ := by
    simp [Prefix.offPart, Prefix.scale, Prefix.leaf, transverse, ωhard]
  rw [hrow] at hent
  have : (SJ.PJ.γ : ℂ) ≠ 0 := by exact_mod_cast hγ.ne'
  exact this hent

/-! ## Y-4 -/

theorem reg_hardJ : (((sOutY SJ.PJ SJ.nJ ωhard 0 1).regular.take 2).map
    (fun x => (x.deg, x.visit.lo, x.wt))) = [(4, 0, 1), (4, 0, 0)] := by
  rw [sOutY_hardJ]; exact reg_hardY

theorem diag_hardJ : (((sOutY SJ.PJ SJ.nJ ωhard 0 1).diagonal.take 2).map
    (fun x => (x.deg, x.visit.lo, x.wt))) = [(1, 0, 0), (2, 0, 1)] := by
  rw [sOutY_hardJ]; exact ydiag_hard

theorem orig_hardJ : (((sOrigsY SJ.PJ SJ.nJ ωhard 0 1).take 1).map
    (fun r => (r.born, r.seed.deg, r.seed.visit.lo, r.seed.wt))) = [(1, 1, 0, 1)] := by
  rw [sOrigsY_hardJ]; exact yprun_head

/-- A live ordinary name at the hard site (grade 4, weight 1). -/
theorem ord_live_hardJ : Nonempty (OrdIdxY (sOutY SJ.PJ SJ.nJ ωhard 0 1)) := by
  have hl : 0 < (sOutY SJ.PJ SJ.nJ ωhard 0 1).regular.length := by
    have h := congrArg List.length reg_hardJ
    simp only [List.length_map, List.length_take, List.length_cons, List.length_nil] at h
    omega
  have h1 := congrArg (fun l => l[0]?) reg_hardJ
  simp only [List.getElem?_map, List.getElem?_take] at h1
  rw [List.getElem?_eq_getElem hl] at h1
  have h2 : (sOutY SJ.PJ SJ.nJ ωhard 0 1).regular[0].visit.lo = 0 ∧
      (sOutY SJ.PJ SJ.nJ ωhard 0 1).regular[0].wt = 1 := by
    simp at h1; exact ⟨h1.2.1, h1.2.2⟩
  refine ⟨⟨⟨Sum.inl ⟨0, hl⟩, ⟨0, ?_⟩⟩, ?_⟩⟩
  · show ((0 : Fin 1).val : ℤ) = ((sOutY SJ.PJ SJ.nJ ωhard 0 1).regular.get ⟨0, hl⟩).visit.lo
    rw [List.get_eq_getElem, h2.1]; rfl
  · show ((sOutY SJ.PJ SJ.nJ ωhard 0 1).regular.get ⟨0, hl⟩).wt ≠ 0
    rw [List.get_eq_getElem, h2.2]; norm_num

/-- A live positive atom at the hard site (the diagonal record `D_2`, grade 2, weight 1). -/
theorem pos_live_hardJ : Nonempty (PosIdxY (sOutY SJ.PJ SJ.nJ ωhard 0 1)) := by
  have hl : 1 < (sOutY SJ.PJ SJ.nJ ωhard 0 1).diagonal.length := by
    have h := congrArg List.length diag_hardJ
    simp only [List.length_map, List.length_take, List.length_cons, List.length_nil] at h
    omega
  have h1 := congrArg (fun l => l[1]?) diag_hardJ
  simp only [List.getElem?_map, List.getElem?_take] at h1
  rw [List.getElem?_eq_getElem hl] at h1
  have h2 : (sOutY SJ.PJ SJ.nJ ωhard 0 1).diagonal[1].visit.lo = 0 ∧
      (sOutY SJ.PJ SJ.nJ ωhard 0 1).diagonal[1].wt = 1 := by
    simp at h1; exact ⟨h1.2.1, h1.2.2⟩
  refine ⟨⟨⟨⟨1, hl⟩, ⟨0, ?_⟩⟩, ?_⟩⟩
  · show ((0 : Fin 1).val : ℤ) = ((sOutY SJ.PJ SJ.nJ ωhard 0 1).diagonal.get ⟨1, hl⟩).visit.lo
    rw [List.get_eq_getElem, h2.1]; rfl
  · show ((sOutY SJ.PJ SJ.nJ ωhard 0 1).diagonal.get ⟨1, hl⟩).wt ≠ 0
    rw [List.get_eq_getElem, h2.2]; norm_num

theorem origs_len_hardJ : 0 < (sOrigsY SJ.PJ SJ.nJ ωhard 0 1).length := by
  have h := congrArg List.length orig_hardJ
  simp only [List.length_map, List.length_take, List.length_cons, List.length_nil] at h
  omega

/-- The live first origin at the hard site. -/
def r0 : OrigIdxY (sOrigsY SJ.PJ SJ.nJ ωhard 0 1) :=
  ⟨⟨0, origs_len_hardJ⟩, by
    have h1 := congrArg (fun l => l[0]?) orig_hardJ
    simp only [List.getElem?_map, List.getElem?_take] at h1
    rw [List.getElem?_eq_getElem origs_len_hardJ] at h1
    have h2 : ((sOrigsY SJ.PJ SJ.nJ ωhard 0 1)[0]'origs_len_hardJ).seed.wt = 1 := by
      simp at h1; exact h1.2.2.2
    show ((sOrigsY SJ.PJ SJ.nJ ωhard 0 1).get ⟨0, origs_len_hardJ⟩).seed.wt ≠ 0
    rw [List.get_eq_getElem, h2]; norm_num⟩

/-- **The live first origin is nonzero at creation** (`nz = true`): its record is the stage-1
residual of the letter, `γ X_0 ≠ 0`. -/
theorem nz_r0 : nzY SJ.PJ SJ.nJ ωhard 0 1 r0 = true := by
  have hlen : 0 < (origs SJ.PJ SJ.nJ ωhard 0 1).length := by
    rw [(origOLY SJ.PJ SJ.nJ ωhard 0 1).length]; exact origs_len_hardJ
  have hh := prun_head SJ.PJ.χ SJ.nJ 3 (mask SJ.nJ ωhard) SJ.PJ.γ ωhard mask_hardJ 2
  have he : origs SJ.PJ SJ.nJ ωhard 0 1 = prun SJ.PJ.χ SJ.nJ 3 (mask SJ.nJ ωhard) SJ.PJ.γ ωhard 0 1 3 := by
    show prun SJ.PJ.χ SJ.nJ (K SJ.PJ) (mask SJ.nJ ωhard) SJ.PJ.γ ωhard 0 1 (K SJ.PJ) = _
    rw [K_PJ]
  rw [← he, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at hh
  have hseed : (origs SJ.PJ SJ.nJ ωhard 0 1)[0].seed = Prefix.residual SJ.PJ.χ SJ.nJ ωhard 0
      (Prefix.offPart (Prefix.leaf SJ.PJ.γ ωhard 0 0)) := by simpa using hh
  unfold nzY
  rw [decide_eq_true_iff]
  show ((origs SJ.PJ SJ.nJ ωhard 0 1).get (origIdxY SJ.PJ SJ.nJ ωhard 0 1 r0.1)).seed.value ≠ 0
  have hidx : origIdxY SJ.PJ SJ.nJ ωhard 0 1 r0.1 = ⟨0, hlen⟩ := Fin.ext rfl
  rw [hidx, List.get_eq_getElem, hseed]
  exact residual_hard_ne

/-- **Non-vacuity with a hard site (stage Y-4).** At `SJ.PJ` and the one-site sample `ωhard`
(`Γ_0 = 1 ≥ τ_0`: the site is hard) every hypothesis of the start invariant and of Lemma R (ii)
holds; the start with the paper's roster has a live ordinary name, a live positive atom, and a live
origin nonzero at creation, so the register has a waiting object. -/
theorem nv_hard (plus : Config 1) :
    mask SJ.nJ ωhard 0 = true ∧
      Hyp SJ.PJ parP1 SJ.nJ 1 ωhard ∧ I1YInvA.P2MY SJ.PJ SJ.nJ ωhard 0 1 ∧
      I1YInvB.InvRY SJ.PJ (sOutY SJ.PJ SJ.nJ ωhard 0 1) (sOrigsY SJ.PJ SJ.nJ ωhard 0 1) ∧
      SJ.PJ.Small RunInst.θ0 ∧ SJ.PJ.Compat RunInst.K0 ∧
      RP.StartInv SJ.PJ ωhard 0 parP1 (startY SJ.PJ SJ.nJ ωhard 0 1 parP1 plus)
        (startReg SJ.PJ SJ.nJ ωhard 0 1 parP1) ∧
      Nonempty (OrdIdxY (sOutY SJ.PJ SJ.nJ ωhard 0 1)) ∧
      Nonempty (PosIdxY (sOutY SJ.PJ SJ.nJ ωhard 0 1)) ∧
      (∃ r : OrigIdxY (sOrigsY SJ.PJ SJ.nJ ωhard 0 1), nzY SJ.PJ SJ.nJ ωhard 0 1 r = true) ∧
      (startReg SJ.PJ SJ.nJ ωhard 0 1 parP1).waiting ≠ [] := by
  have hL := SJ.legal_params ωhard ωhard_unit
  have hS := startY_inv_PJ ωhard_unit 0 1 plus
  refine ⟨mask_hardJ, hL.1, I1YP2.p2mY_of_hyp hL.1, invRY_PJ ωhard 0 1, hL.2.2.1, hL.2.2.2.1, hS,
    ord_live_hardJ, pos_live_hardJ, ⟨r0, nz_r0⟩, ?_⟩
  obtain ⟨w, -⟩ := hS.inv.pend.o.waits r0 rfl nz_r0
  intro hnil
  let w' : Fin (startReg SJ.PJ SJ.nJ ωhard 0 1 parP1).waiting.length := w
  have hlt : (w' : ℕ) < (startReg SJ.PJ SJ.nJ ωhard 0 1 parP1).waiting.length := w'.isLt
  have h0 : (startReg SJ.PJ SJ.nJ ωhard 0 1 parP1).waiting.length = 0 := by rw [hnil]; rfl
  omega

end I1YNV
