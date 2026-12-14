import imbrie.QUNvItem
import imbrie.I1RLDefs
import imbrie.QULocNF
import imbrie.QUNearDef
import imbrie.QUNearAlg

/-! # QUNvRes · the residual of a principal from the shells, and the hypotheses of the pass assembled (B3)

Round of 2026-12-08 00:25, worker `QUNv` (`UP_BRIEF2.md`). Log: `QU_NVAL_log.md`.

`QUNvItem.Hyp` asks a bound on the move of the residual `R_g` of every selected principal. Here it is
derived from the other hypotheses:

* `fib`, `Aghat_eq_sum`, `Aghat_partner`: `Â_g` is the sum of the capped shells of `g`, and `Â_{g'}` of the
  partner principal is the sum of the PARTNER shells (the accepted shells of `g` and of `g'` correspond,
  `QUNv.eAccU_fst`); `Aghat_near`, `Aghat_norm`, `Aghat_norm'`;
* `D_near_total`: the reference moves by the atoms' shifts up to the atoms' bounds (total form);
* **`res_near`**: `‖R_{g'} − R_g‖ ≤ resB g` with
  `resB g = ηo g` for a refused `g` (the residual is the record), and for a short `g`
  `ηo g + ηd g + 2 (Σ_x rs x · Ms x) · N_D + 2 (Σ_x Ms x) · η_D`, the sums over the accepted shells of `g`,
  `N_D ≥ ‖D'‖`, `η_D ≥ ‖D' − D‖` (`QUNearAlg.norm_res_sub_le`); `resN_near`: the size of the partner;
* **`hyp_of`**: `QUNvItem.Hyp` for the bounds with `ηR := resB`, `NR := resNB`, from: the old items, the
  split modulus, the shell modulus with its majorants, and the two bounds on the reference. So the
  hypotheses of `QUNv.pass_item` are the per-item bounds of the inputs and the moduli of the two primitives,
  nothing else.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QUNv

open MBL Matrix PX PX.PW I1RLDefs QULocNF QUNear QUNearAlg

variable {L : ℕ}

/-- The accepted shells of a principal. -/
def fib (P : Params) (Y : GState L) (i : Y.st.ord.idx) : Finset (AccN P Y.st (lF P Y)) :=
  univ.filter fun x => x.1.1 = i

/-- `Â_g` is the sum of the capped shells of `g` (a short principal). -/
theorem Aghat_eq_sum {P : Params} {Y : GState L} (π : I1WPass.Prim Y.st) (i : Y.st.ord.idx)
    (hi : i ∈ shortN P Y.st (lF P Y)) :
    I1WPass.Aghat P Y.st π i = ∑ x ∈ fib P Y i, ah π x := by
  unfold I1WPass.Aghat
  refine Finset.sum_bij
    (fun t ht => (⟨(i, t), (I1JNat.mem_accSet P Y.st (lF P Y) (i, t)).2 ⟨hi, ht⟩⟩ :
      AccN P Y.st (lF P Y)))
    (fun t ht => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    (fun a _ b _ h => congrArg (fun x : AccN P Y.st (lF P Y) => x.1.2) h)
    (fun x hx => ?_) (fun t ht => rfl)
  obtain ⟨⟨i', t⟩, hm⟩ := x
  obtain rfl : i' = i := (Finset.mem_filter.1 hx).2
  exact ⟨t, ((I1JNat.mem_accSet P Y.st (lF P Y) (i', t)).1 hm).2, rfl⟩

section Res
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st)

omit π in
/-- `Â` of the partner principal is the sum of the partner shells. -/
theorem Aghat_partner (i : Y.st.ord.idx) (hi : i ∈ shortN P Y.st (lF P Y)) :
    I1WPass.Aghat P' Y'.st π' (eoU c.e i) = ∑ x ∈ fib P Y i, ah π' (eAccU c x) := by
  rw [Aghat_eq_sum π' (eoU c.e i) ((short_eoU c i).2 hi)]
  refine (Finset.sum_equiv (eAccU c) (fun x => ?_) (fun _ _ => rfl)).symm
  simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [eAccU_fst]
  exact ⟨fun h => congrArg _ h, fun h => (eoU c.e).injective h⟩

variable {B : Bds P Y}

theorem Aghat_near (hs : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ B.rs x * B.Ms x) (i : Y.st.ord.idx)
    (hi : i ∈ shortN P Y.st (lF P Y)) :
    ‖I1WPass.Aghat P' Y'.st π' (eoU c.e i) - I1WPass.Aghat P Y.st π i‖ ≤
      ∑ x ∈ fib P Y i, B.rs x * B.Ms x := by
  rw [Aghat_partner c π' i hi, Aghat_eq_sum π i hi, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hs x)

omit c π' in
theorem Aghat_norm (hm : ∀ x, ‖ah π x‖ ≤ B.Ms x) (i : Y.st.ord.idx)
    (hi : i ∈ shortN P Y.st (lF P Y)) :
    ‖I1WPass.Aghat P Y.st π i‖ ≤ ∑ x ∈ fib P Y i, B.Ms x := by
  rw [Aghat_eq_sum π i hi]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hm x)

omit π in
theorem Aghat_norm' (hm' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ B.Ms x) (i : Y.st.ord.idx)
    (hi : i ∈ shortN P Y.st (lF P Y)) :
    ‖I1WPass.Aghat P' Y'.st π' (eoU c.e i)‖ ≤ ∑ x ∈ fib P Y i, B.Ms x := by
  rw [Aghat_partner c π' i hi]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hm' x)

end Res

/-- **The reference moves by the atoms' shifts up to the atoms' bounds** (total form). -/
theorem D_near_total {Y Y' : GState L} (e : LocIso (UL L) Y Y') {sa : Y.st.aIdx → Op L}
    {ηa : Y.st.aIdx → ℝ}
    (h : ∀ j, ‖(Y'.st.atom (eaU e j)).op - (Y.st.atom j).op - sa j‖ ≤ ηa j) :
    ‖Y'.st.D - Y.st.D - ∑ j, sa j‖ ≤ ∑ j, ηa j := by
  have hY' : Y'.st.D = ∑ j, (Y'.st.atom (eaU e j)).op :=
    (Fintype.sum_equiv (eaU e) (fun j => (Y'.st.atom (eaU e j)).op) (fun j' => (Y'.st.atom j').op)
      fun _ => rfl).symm
  rw [hY']
  unfold PX.State.D
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h j)

/-- **The bound of the residual of a selected principal.** -/
def Bds.resB {P : Params} {Y : GState L} (B : Bds P Y) (ND ηD : ℝ) (i : Y.st.ord.idx) : ℝ :=
  if lF P Y i then B.ηo i
  else B.ηo i + B.ηd i + 2 * (∑ x ∈ fib P Y i, B.rs x * B.Ms x) * ND +
    2 * (∑ x ∈ fib P Y i, B.Ms x) * ηD

/-- The bound of the size of the partner's residual. -/
def Bds.resNB {P : Params} {Y : GState L} (B : Bds P Y) (ND : ℝ) (i : Y.st.ord.idx) : ℝ :=
  if lF P Y i then B.No i else B.No i + B.Nd i + 2 * (∑ x ∈ fib P Y i, B.Ms x) * ND

section Res2
variable {Y Y' : GState L} {P P' : Params} (c : PCtx P P' Y Y') (π : I1WPass.Prim Y.st)
  (π' : I1WPass.Prim Y'.st) {B : Bds P Y}

/-- **The residual of a selected principal and of its partner.** -/
theorem res_near
    (hord : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ B.ηo i)
    (hsplit : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - π.gd i‖ ≤ B.ηd i)
    (hs : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ B.rs x * B.Ms x) (hm : ∀ x, ‖ah π x‖ ≤ B.Ms x)
    {ND ηD : ℝ} (hND : ‖Y'.st.D‖ ≤ ND) (hηD : ‖Y'.st.D - Y.st.D‖ ≤ ηD) (i : Y.st.ord.idx)
    (hi : i ∈ Weak.sel P Y.st) :
    ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i) - RN P Y.st (lF P Y) π i‖ ≤ B.resB ND ηD i := by
  unfold RN Bds.resB
  by_cases hl : lF P Y i
  · rw [QUNear.ite_pos' hl, QUNear.ite_pos' ((lng_eoU c i hi).2 hl), QUNear.ite_pos' hl]
    exact hord i
  · have hl' : ¬ lF P' Y' (eoU c.e i) := fun h' => hl ((lng_eoU c i hi).1 h')
    have hsh : i ∈ shortN P Y.st (lF P Y) := Finset.mem_filter.2 ⟨hi, hl⟩
    rw [QUNear.ite_neg' hl, QUNear.ite_neg' hl', QUNear.ite_neg' hl]
    have hg : ‖I1WPass.goff Y'.st π' (eoU c.e i) - I1WPass.goff Y.st π i‖ ≤ B.ηo i + B.ηd i := by
      have e3 : I1WPass.goff Y'.st π' (eoU c.e i) - I1WPass.goff Y.st π i =
          ((Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op) -
            (π'.gd (eoU c.e i) - π.gd i) := by
        unfold I1WPass.goff
        abel
      rw [e3]
      exact (norm_sub_le _ _).trans (add_le_add (hord i) (hsplit i hsh))
    have hA := Aghat_near c π π' hs i hsh
    have hN := Aghat_norm π hm i hsh
    have h0 : 0 ≤ ∑ x ∈ fib P Y i, B.rs x * B.Ms x := (norm_nonneg _).trans hA
    have h1 : 2 * ‖I1WPass.Aghat P' Y'.st π' (eoU c.e i) - I1WPass.Aghat P Y.st π i‖ * ‖Y'.st.D‖ ≤
        2 * (∑ x ∈ fib P Y i, B.rs x * B.Ms x) * ND :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA zero_le_two) hND (norm_nonneg _)
        (mul_nonneg zero_le_two h0)
    have h2 : 2 * ‖I1WPass.Aghat P Y.st π i‖ * ‖Y'.st.D - Y.st.D‖ ≤
        2 * (∑ x ∈ fib P Y i, B.Ms x) * ηD :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN zero_le_two) hηD (norm_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans hN))
    refine (norm_res_sub_le (I1WPass.goff Y.st π i) (I1WPass.goff Y'.st π' (eoU c.e i))
      (I1WPass.Aghat P Y.st π i) (I1WPass.Aghat P' Y'.st π' (eoU c.e i)) Y.st.D Y'.st.D).trans ?_
    linarith

omit π in
/-- The size of the partner's residual. -/
theorem resN_near (hordN : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op‖ ≤ B.No i)
    (hsplitN : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i)‖ ≤ B.Nd i)
    (hm' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ B.Ms x) {ND : ℝ} (hND : ‖Y'.st.D‖ ≤ ND)
    (i : Y.st.ord.idx) (hi : i ∈ Weak.sel P Y.st) :
    ‖RN P' Y'.st (lF P' Y') π' (eoU c.e i)‖ ≤ B.resNB ND i := by
  unfold RN Bds.resNB
  by_cases hl : lF P Y i
  · rw [QUNear.ite_pos' ((lng_eoU c i hi).2 hl), QUNear.ite_pos' hl]
    exact hordN i
  · have hl' : ¬ lF P' Y' (eoU c.e i) := fun h' => hl ((lng_eoU c i hi).1 h')
    have hsh : i ∈ shortN P Y.st (lF P Y) := Finset.mem_filter.2 ⟨hi, hl⟩
    rw [QUNear.ite_neg' hl', QUNear.ite_neg' hl]
    have hg : ‖I1WPass.goff Y'.st π' (eoU c.e i)‖ ≤ B.No i + B.Nd i := by
      unfold I1WPass.goff
      exact (norm_sub_le _ _).trans (add_le_add (hordN i) (hsplitN i hsh))
    have hN := Aghat_norm' c π' hm' i hsh
    have hc : ‖PX.comm (I1WPass.Aghat P' Y'.st π' (eoU c.e i)) Y'.st.D‖ ≤
        2 * (∑ x ∈ fib P Y i, B.Ms x) * ND := by
      refine (norm_cm_le _ _).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hN zero_le_two) hND (norm_nonneg _)
        (mul_nonneg zero_le_two ((norm_nonneg _).trans hN))
    exact (norm_add_le _ _).trans (by linarith)

/-- **The hypotheses of the pass from the old items and the moduli of the two primitives.** -/
theorem hyp_of
    (hatom : ∀ j, ‖(Y'.st.atom (eaU c.e j)).op - (Y.st.atom j).op - B.sa j‖ ≤ B.ηa j)
    (hord : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op - (Y.st.ord.entry i).op‖ ≤ B.ηo i)
    (hordN : ∀ i, ‖(Y'.st.ord.entry (eoU c.e i)).op‖ ≤ B.No i)
    (hpend : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op - (Y.st.pend.entry q).op‖ ≤ B.ηp q)
    (hpendN : ∀ q, ‖(Y'.st.pend.entry (epU c.e c.hne c.hne' q)).op‖ ≤ B.Np q)
    (hsplit : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i) - π.gd i‖ ≤ B.ηd i)
    (hsplitN : ∀ i, i ∈ shortN P Y.st (lF P Y) → ‖π'.gd (eoU c.e i)‖ ≤ B.Nd i)
    (hs : ∀ x, ‖ah π' (eAccU c x) - ah π x‖ ≤ B.rs x * B.Ms x) (hm : ∀ x, ‖ah π x‖ ≤ B.Ms x)
    (hm' : ∀ x, ‖ah π' (eAccU c x)‖ ≤ B.Ms x) {ND ηD : ℝ} (hND : ‖Y'.st.D‖ ≤ ND)
    (hηD : ‖Y'.st.D - Y.st.D‖ ≤ ηD) :
    Hyp c π π' { B with ηR := B.resB ND ηD, NR := B.resNB ND } where
  atom := hatom
  ord := hord
  ordN := hordN
  pend := hpend
  pendN := hpendN
  split := hsplit
  splitN := hsplitN
  shell := hs
  maj := hm
  maj' := hm'
  res := fun i hi => res_near c π π' hord hsplit hs hm hND hηD i hi
  resN := fun i hi => resN_near c π' hordN hsplitN hm' hND i hi

end Res2

end QUNv
