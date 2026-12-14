import imbrie.QLStep
import imbrie.I1RLStep
import imbrie.ARFarTail

/-! # QPRLCov · Lemma RL values across a birth near the box (QA round, package RLCOV)

Log `QP_RLCOV_log.md`.

**Verdict (a).** In the two runs that Lemma RL (iv) compares for the consumers of `Remaining3`
(`QPRLK.PrinLocT1''.val`: `runT` at `ω` and `runL` at the local sample; `QPRLT2.RLT2Hyp.row_loc`:
`frun` at `ext Q ω` and `fullRun` at `ω`), the oracle is **the same** `F.D L`. The rotation of a birth
`oRot P D Z C B = controlled (clip B) (e ↦ D.U (clip B) (slice (clip B) (birthOp P Z C B) e))` is a
function of `(D, clip B, birthOp P Z C B)` only, so **equal birth matrices give literally equal
rotations** (`oRot_congr`); no gauge freedom enters. The gauge phenomenon of `QPGaugeAlg.conj_gauge`
arises only for two *different* oracles `D ≠ D'` (as in RL3 `meas''`), where the slices are equal but
the frames are not. `QLStep.StepConj` is stated for general `D, D'` and is false in that generality;
the near case needs `D' = D` (QL finding F3) and equal birth matrices (QL finding F4: one more box
increment), not a covariant restatement.

**Contents.**
* `oRot_congr`: same oracle, equal birth matrix ⇒ equal rotation.
* `conj_split`, `NearSplit`, `conj_of_nearSplit`: if `T = N M`, `T' = N M'` with `M, M'` supported off
  `Kp`, then `T F T* = T' F T'*` for every `F` supported in `Kp`.
* `prod_filter_split`, `nearSplit_of_lists`: for pairwise commuting factor lists whose factors not
  supported off `Kp` agree up to order, `NearSplit` holds.
* `NearFactors`, `nearSplit_of_factors`: the same for the factor lists of `StrongData.Tall`.
* `NearStep` (**frozen hypothesis structure**, the open part of the near case) and **`stepConj_of_nearStep`**. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QPRLCov

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.FH I1RLStep QLStep

variable {L : ℕ}

/-! ## 1. Same oracle, equal birth matrix ⇒ equal rotation (no gauge) -/

/-- **The rotation of a birth is a function of the oracle and the birth matrix.** Two samples whose
birth matrices of the triple `(C, B)` are equal, run with the same oracle `D`, give the same rotation:
equality, not equality up to a phase. -/
theorem oRot_congr {P P' : Params} (D : RS.Diag L) {Z Z' : GState L} {C B : PP.Iv}
    (h : birthOp P Z C B = birthOp P' Z' C B) : oRot P D Z C B = oRot P' D Z' C B := by
  unfold oRot
  rw [h]

/-! ## 2. Splitting the product of the rotations -/

/-- Conjugation by `N M` and by `N M'` agree on `F` when `M`, `M'` commute with `F`. -/
theorem conj_split (N M M' : unitaryGroup (Config L) ℂ) {F : Op L}
    (h : Commute (M : Op L) F) (h' : Commute (M' : Op L) F) :
    ((N * M' : unitaryGroup (Config L) ℂ) : Op L) * F * star ((N * M' : unitaryGroup (Config L) ℂ) : Op L) =
      ((N * M : unitaryGroup (Config L) ℂ) : Op L) * F * star ((N * M : unitaryGroup (Config L) ℂ) : Op L) := by
  have e1 : ((N * M' : unitaryGroup (Config L) ℂ) : Op L) * F * star ((N * M' : unitaryGroup (Config L) ℂ) : Op L)
      = (N : Op L) * ((M' : Op L) * F * star (M' : Op L)) * star (N : Op L) := by
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]
  have e2 : ((N * M : unitaryGroup (Config L) ℂ) : Op L) * F * star ((N * M : unitaryGroup (Config L) ℂ) : Op L)
      = (N : Op L) * ((M : Op L) * F * star (M : Op L)) * star (N : Op L) := by
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]
  rw [e1, e2, PX.conj_of_commute M' h', PX.conj_of_commute M h]

/-- **`T` and `T'` share their factors near `Kp`**: `T = N M`, `T' = N M'`, with `M`, `M'` supported
off `Kp`. -/
def NearSplit (Kp : Finset (Fin L)) (T T' : unitaryGroup (Config L) ℂ) : Prop :=
  ∃ N M M' : unitaryGroup (Config L) ℂ, T = N * M ∧ T' = N * M' ∧
    MFI.SupportedOn Kpᶜ (M : Op L) ∧ MFI.SupportedOn Kpᶜ (M' : Op L)

theorem conj_of_nearSplit {Kp : Finset (Fin L)} {T T' : unitaryGroup (Config L) ℂ}
    (h : NearSplit Kp T T') {F : Op L} (hF : MFI.SupportedOn Kp F) :
    (T' : Op L) * F * star (T' : Op L) = (T : Op L) * F * star (T : Op L) := by
  obtain ⟨N, M, M', rfl, rfl, hM, hM'⟩ := h
  exact conj_split N M M' (BoundedMBL.commute_supported_disjoint hM hF disjoint_compl_left)
    (BoundedMBL.commute_supported_disjoint hM' hF disjoint_compl_left)

/-- A product of pairwise commuting factors is the product of the factors with `p` times the product
of the others. -/
theorem prod_filter_split {G : Type*} [Monoid G] (p : G → Bool) :
    ∀ l : List G, l.Pairwise Commute →
      l.prod = (l.filter p).prod * (l.filter (fun g => !p g)).prod
  | [], _ => by simp
  | a :: t, hl => by
    rw [List.pairwise_cons] at hl
    have ih := prod_filter_split p t hl.2
    by_cases hp : p a = true
    · simp only [List.prod_cons, List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        ih, mul_assoc]
    · have hc : Commute a (t.filter p).prod :=
        Commute.list_prod_right _ _ fun y hy => hl.1 y (List.mem_of_mem_filter hy)
      have hp' : p a = false := by simpa using hp
      simp only [List.prod_cons, List.filter_cons, hp', Bool.not_false, ↓reduceIte, Bool.false_eq_true, ih,
        ← mul_assoc, hc.eq]

/-- The factors that are **not** supported off `Kp` (the near factors). -/
def nearP (Kp : Finset (Fin L)) (u : unitaryGroup (Config L) ℂ) : Bool :=
  !decide (MFI.SupportedOn Kpᶜ (u : Op L))

theorem nearSplit_of_lists (Kp : Finset (Fin L)) (l l' : List (unitaryGroup (Config L) ℂ))
    (hl : l.Pairwise Commute) (hl' : l'.Pairwise Commute)
    (hperm : (l.filter (nearP Kp)).Perm (l'.filter (nearP Kp))) :
    NearSplit Kp l.prod l'.prod := by
  have far : ∀ m : List (unitaryGroup (Config L) ℂ),
      MFI.SupportedOn Kpᶜ ((m.filter (fun g => !nearP Kp g)).prod : Op L) := by
    intro m
    have h := ARFarTail.product_supported Kpᶜ (m.filter (fun g => !nearP Kp g)) (by
      intro V hV
      have := (List.mem_filter.1 hV).2
      simpa [nearP] using this)
    simpa [ARFarTail.product, List.prod_eq_foldr] using h
  refine ⟨(l.filter (nearP Kp)).prod, (l.filter (fun g => !nearP Kp g)).prod,
    (l'.filter (fun g => !nearP Kp g)).prod, prod_filter_split _ l hl, ?_, far l, far l'⟩
  rw [prod_filter_split (nearP Kp) l' hl',
    hperm.prod_eq' (hl.sublist List.filter_sublist)]

/-! ## 3. The factors of `Tall` -/

/-- The factor list of `T = ∏_{c′} T_{c′}` (`StrongData.Tall = gates (part.parts T)`). -/
def facs {I : Inter L} (s : StrongData I) : List (unitaryGroup (Config L) ℂ) :=
  (s.part.parts s.T).map Prod.snd

theorem Tall_eq_prod {I : Inter L} (s : StrongData I) : s.Tall = (facs s).prod := rfl

/-- **The factor lists of two strong steps share their near factors** (up to order) and each list is
pairwise commuting. -/
structure NearFactors (Kp : Finset (Fin L)) {I I' : Inter L} (s : StrongData I) (s' : StrongData I') :
    Prop where
  comm : (facs s).Pairwise Commute
  comm' : (facs s').Pairwise Commute
  perm : ((facs s).filter (nearP Kp)).Perm ((facs s').filter (nearP Kp))

theorem nearSplit_of_factors {Kp : Finset (Fin L)} {I I' : Inter L} {s : StrongData I}
    {s' : StrongData I'} (h : NearFactors Kp s s') : NearSplit Kp s.Tall s'.Tall := by
  rw [Tall_eq_prod, Tall_eq_prod]
  exact nearSplit_of_lists Kp _ _ h.comm h.comm' h.perm

/-! ## 4. The near case of `StepConj` -/

section Step
variable {P P' : Params} {D D' : RS.Diag L} {Z Z' : GState L}
  {bs bs' : List (PP.Iv × PP.Iv × PP.Iv)} {x x' : CC} {K : Finset (Fin L)}

/-- **FROZEN. The open part of a strong step with births near the box**, on an outer box `Kp ⊇ K`:
the factors of `T` and `T'` agree near `Kp` (`NearFactors`), and the tables inside `K` have equal
sums of assigned items, supported in `Kp`. In the runs RL (iv) compares, `D' = D`, and the near
factors are equal by `oRot_congr` once the birth matrices agree (log §2). -/
structure NearStep (hy : Hyp P P' Z Z' bs bs' x x' K) (R R' : PP.Reg) (Kp : Finset (Fin L)) : Prop where
  sub : K ⊆ Kp
  fac : NearFactors Kp (opData P D Z bs x R).toStrongData (opData P' D' Z' bs' x' R').toStrongData
  atab : ∀ (τ : OTIdx (L := L) bs) (hj : (oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K),
    (opData P' D' Z' bs' x' R').Atab (tabE hy ⟨τ, hj⟩).1 = (opData P D Z bs x R).Atab τ
  atab_supp : ∀ (τ : OTIdx (L := L) bs) (_hj :(oPart (L := L) x).phys {oCell bs x τ} ∪ clip L (oB τ) ⊆ K),
    MFI.SupportedOn Kp ((opData P D Z bs x R).Atab τ)

/-- **`StepConj` from `NearStep`.** -/
theorem stepConj_of_nearStep {R R' : PP.Reg} {hy : Hyp P P' Z Z' bs bs' x x' K} {Kp : Finset (Fin L)}
    (h : NearStep (D := D) (D' := D') hy R R' Kp) : StepConj (D := D) (D' := D') hy R R' := by
  have hs := nearSplit_of_factors h.fac
  refine ⟨fun F hF => conj_of_nearSplit hs (QLPass.supp_mono hF h.sub), fun τ hj => ?_⟩
  show ((opData P' D' Z' bs' x' R').Tall : Op L) * (opData P' D' Z' bs' x' R').Atab (tabE hy ⟨τ, hj⟩).1 *
      star ((opData P' D' Z' bs' x' R').Tall : Op L) =
    ((opData P D Z bs x R).Tall : Op L) * (opData P D Z bs x R).Atab τ *
      star ((opData P D Z bs x R).Tall : Op L)
  rw [h.atab τ hj]
  exact conj_of_nearSplit hs (h.atab_supp τ hj)

end Step

end QPRLCov
