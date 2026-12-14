import imbrie.I1FInst
import imbrie.I1MRule
import imbrie.I1MStep
import imbrie.I1OpStep
import imbrie.I1WRun
import imbrie.I1TCover
import imbrie.I1TStep
import imbrie.I1VFrame

/-!
# I1MRuleCore: T6's `CoreOK` along the rule's own history (worker T7, task M-3)

T6's `CoreOK` of a core of `𝔚` asks (a) its physical table be `S^* diag(e) S` with real `e` reading the
guard, (b) if `χ ≠ 0`: `g > 0` and two labels of one context of `S ∖ B` that differ on `B` have `e` at
least `g` apart, (c) if `χ ≠ 1`: a frame factorisation (void on the rule's run, every gate is one).

* **`diag_gap`** (spectral, Mathlib only): if `U A U^* = diag d` for a Hermitian `A` whose eigenvalues
  are pairwise `thr`-separated, distinct diagonal positions of `d` are `thr`-separated (the multiset of
  the `d`s is the multiset of the eigenvalues, `Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`).
* `Ftab_join` (a new table is the rule `D` applied slice by slice: `T_B K_B T_B^*`), `Ftab_herm`,
  **`Ftab_gap`**: in one context of `S ∖ B` the energies of a new table are the diagonal of the
  diagonalised slice, so the gate's gaps `≥ 2g_B` (`GapOK`) carry over.
* `TabGap` (stored `g_B > 0`, table energies `g_B`-separated in each context), **`tabGap_wStep`**: kept
  by a clock of `𝔚` (old tables unchanged, `setGates` writes only the new keys; new tables by `Ftab_gap`).
* Along the rule's history: `tabCoh_rRun` ((X2) without the split), `tabGap_rRun`, **`coreAt_rule`**
  (`CoreOK` at every clock `≤ N`, with `coreAt_at`).

Log: `imbrie/I1M_log.md`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1MRuleCore

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1OpStep I1WRun I1TCover I1TStep I1MRule I1VFrame
open Birth.Stage (Numerics)

variable {L : ℕ}

section Spec
open Polynomial

theorem diag_gap {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (U : Matrix n n ℂ) (hU1 : star U * U = 1) (d : n → ℂ)
    (hd : U * A * star U = diagonal d) {thr : ℝ} (hthr : 0 < thr)
    (hgap : ∀ x y, x ≠ y → thr ≤ |hA.eigenvalues x - hA.eigenvalues y|) {a b : n} (hab : a ≠ b) :
    thr ≤ ‖d a - d b‖ := by
  have hc : A.charpoly = (diagonal d).charpoly := by
    refine Matrix.charpoly_eq_of_mul_eq_mul (P := star U) ?_ ?_
    · intro h0
      have h1 := congrArg Matrix.det hU1
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    · rw [← hd]
      simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hroots : Multiset.map d Finset.univ.val =
      Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    have e0 : (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ) = fun i => ((hA.eigenvalues i : ℝ) : ℂ) := by
      funext i
      rfl
    rw [hc, Matrix.charpoly_diagonal, e0] at h1
    rw [← h1]
    have e : (∏ i, (X - C (d i))) = ((Finset.univ.val.map d).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [e, Polynomial.roots_multiset_prod_X_sub_C]
  have hinj : Function.Injective fun i => ((hA.eigenvalues i : ℝ) : ℂ) := by
    intro x y hxy
    by_contra hne
    have h1 := hgap x y hne
    have h2 : hA.eigenvalues x = hA.eigenvalues y := Complex.ofReal_injective hxy
    rw [h2, sub_self, abs_zero] at h1
    linarith
  have hnd : (Multiset.map d Finset.univ.val).Nodup := by
    rw [hroots]
    exact Multiset.Nodup.map hinj Finset.univ.nodup
  have hdab : d a ≠ d b := fun he =>
    hab ((Multiset.nodup_map_iff_inj_on Finset.univ.nodup).1 hnd a (Finset.mem_univ _) b
      (Finset.mem_univ _) he)
  have ha : d a ∈ Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val := by
    rw [← hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ a)
  have hb : d b ∈ Multiset.map (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val := by
    rw [← hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ b)
  obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 hb
  have hxy : x ≠ y := fun e => hdab (by rw [← hx, ← hy, e])
  rw [← hx, ← hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hgap x y hxy

end Spec

/-! ## The table of a birth: its diagonal in one context is the rotated slice -/

section Table
variable (P : PX.Params) (D : Diag L) (Z : GState L) (R' : PP.Reg) (bs : List (PP.Iv × PP.Iv × PP.Iv))

theorem Ftab_join (hl : BirthLoc P Z R' bs) (hs : BirthSep P Z R' bs) (τ : TIx L bs) :
    (stepData P D Z R' bs).Ftab τ = BHFibers.join (clip L (tB τ)) (fun e =>
      (D.U (clip L (tB τ)) (BHFibers.slice (clip L (tB τ)) (birthOp P Z (tC τ) (tB τ)) e)).val *
        BHFibers.slice (clip L (tB τ)) (birthOp P Z (tC τ) (tB τ)) e *
        star (D.U (clip L (tB τ)) (BHFibers.slice (clip L (tB τ)) (birthOp P Z (tC τ) (tB τ)) e)).val) := by
  have hK := Atab_eq P D Z R' bs hs τ
  have hX : MFI.SupportedOn ((sPart L R').cell (sCell R' bs τ)) ((stepData P D Z R' bs).Atab τ) := by
    rw [hK]
    exact (hl τ).2
  have key := rsG_conj_gates ((sPart L R').cell (sCell R' bs τ)) ((sPart L R').cell_nonempty _)
    ((stepData P D Z R' bs).T (sCell R' bs τ)) ((stepData P D Z R' bs).Atab τ) hX
    (T_supp P D Z R' bs hl _) ((sPart L R').parts (stepData P D Z R' bs).T)
    (Partition.parts_supported _ _ (T_supp P D Z R' bs hl)) (Partition.parts_pairwise _ _) (by
      intro x hx
      obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hx
      by_cases hc : c' = sCell R' bs τ
      · subst hc
        exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ((sPart L R').cell_disjoint hc))
  have e1 : (stepData P D Z R' bs).Ftab τ =
      (BHComponents.gates ((sPart L R').parts (stepData P D Z R' bs).T) : Op L) *
        (stepData P D Z R' bs).Atab τ *
        star (BHComponents.gates ((sPart L R').parts (stepData P D Z R' bs).T) : Op L) := rfl
  rw [e1, key, ite_eq_left ⟨_, List.mem_ofFn.2 ⟨sCell R' bs τ, rfl⟩, rfl⟩,
    T_of_cell P D Z R' bs hs τ, hK]
  exact controlled_conj _ _ _ (hs.flips τ)

theorem Ftab_herm (hH : I1WHerm.HermSt Z.st) (hs : BirthSep P Z R' bs) (τ : TIx L bs) :
    star ((stepData P D Z R' bs).Ftab τ) = (stepData P D Z R' bs).Ftab τ := by
  have hA : star ((stepData P D Z R' bs).Atab τ) = (stepData P D Z R' bs).Atab τ := by
    rw [Atab_eq P D Z R' bs hs τ]
    exact (birthOp_herm P Z hH _ _).eq
  show star (((stepData P D Z R' bs).Tall : Op L) * (stepData P D Z R' bs).Atab τ *
    star ((stepData P D Z R' bs).Tall : Op L)) = _
  rw [star_mul, star_mul, star_star, hA, ← Matrix.mul_assoc]
  rfl

theorem re_sub_of_herm {M : Op L} (hM : star M = M) (s t : Config L) :
    |(M s s).re - (M t t).re| = ‖M s s - M t t‖ := by
  have hz : ∀ u : Config L, (M u u).im = 0 := fun u => by
    have h := congrFun (congrFun hM u) u
    rw [Matrix.star_apply] at h
    exact Complex.conj_eq_iff_im.mp h
  have e : M s s - M t t = (((M s s).re - (M t t).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hz s, hz t]
  rw [e, Complex.norm_real, Real.norm_eq_abs]

/-- **The gap of a new table**: two labels in one context of `S ∖ B` that differ on `B` have table
energies at least `2g` apart when every gap of every slice of `K_B` is at least `2g` (the rule's
gate, `GapOK`). -/
theorem Ftab_gap (hH : I1WHerm.HermSt Z.st) (hl : BirthLoc P Z R' bs) (hs : BirthSep P Z R' bs)
    (τ : TIx L bs) (hcell : (sPart L R').cell (sCell R' bs τ) = clip L (I1VCompose.tS τ))
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ y a a', a ≠ a' → 2 * g ≤
      |lam (birthOp P Z (tC τ) (tB τ)) (clip L (tB τ)) (clip L (I1VCompose.tS τ)) y a -
        lam (birthOp P Z (tC τ) (tB τ)) (clip L (tB τ)) (clip L (I1VCompose.tS τ)) y a'|)
    (s t : Config L) (hst : ∀ i ∈ clip L (I1VCompose.tS τ) \ clip L (tB τ), s i = t i)
    (hne : ¬ ∀ i ∈ clip L (tB τ), s i = t i) :
    2 * g ≤ |(((stepData P D Z R' bs).Ftab τ) s s).re - (((stepData P D Z R' bs).Ftab τ) t t).re| := by
  have hKS : MFI.SupportedOn (clip L (I1VCompose.tS τ)) (birthOp P Z (tC τ) (tB τ)) :=
    hcell ▸ (hl τ).2
  let y : I1FEmb.Cfg (clip L (I1VCompose.tS τ) \ clip L (tB τ)) := fun i => s i.1
  have hsl : ∀ u : Config L, (∀ i ∈ clip L (I1VCompose.tS τ) \ clip L (tB τ), u i = s i) →
      BHFibers.slice (clip L (tB τ)) (birthOp P Z (tC τ) (tB τ)) (BHFibers.labels (clip L (tB τ)) u).2 =
        BHFibers.slice (clip L (tB τ)) (birthOp P Z (tC τ) (tB τ))
          (ctxOut (clip L (tB τ)) (clip L (I1VCompose.tS τ)) y) := by
    intro u hu
    apply slice_congr hKS
    intro i hiS
    have hi : i.1 ∈ clip L (I1VCompose.tS τ) \ clip L (tB τ) := Finset.mem_sdiff.mpr ⟨hiS, i.2⟩
    show u i.1 = ctxOut (clip L (tB τ)) (clip L (I1VCompose.tS τ)) y i
    unfold ctxOut
    simp only [hi, ↓reduceDIte]
    exact hu i.1 hi
  set A := BHFibers.slice (clip L (tB τ)) (birthOp P Z (tC τ) (tB τ))
    (ctxOut (clip L (tB τ)) (clip L (I1VCompose.tS τ)) y) with hAdef
  have hA : A.IsHermitian := (birthOp_herm P Z hH _ _).submatrix _
  set U := (D.U (clip L (tB τ)) A).val with hUdef
  have hdiag : (U * A * star U).IsDiag := D.spec _ A hA
  have hent : ∀ u : Config L, (∀ i ∈ clip L (I1VCompose.tS τ) \ clip L (tB τ), u i = s i) →
      (stepData P D Z R' bs).Ftab τ u u =
        (U * A * star U) (BHFibers.labels (clip L (tB τ)) u).1 (BHFibers.labels (clip L (tB τ)) u).1 := by
    intro u hu
    rw [Ftab_join P D Z R' bs hl hs τ, BHFibers.entry]
    simp only [↓reduceIte]
    rw [hsl u hu]
  have hlam : lam (birthOp P Z (tC τ) (tB τ)) (clip L (tB τ)) (clip L (I1VCompose.tS τ)) y =
      hA.eigenvalues := by
    unfold lam
    split_ifs with h
    · rfl
    · exact absurd hA h
  have hgap' : ∀ x x', x ≠ x' → 2 * g ≤ |hA.eigenvalues x - hA.eigenvalues x'| := by
    intro x x' hxx
    rw [← hlam]
    exact hgap y x x' hxx
  have hU1 : star U * U = 1 := (D.U (clip L (tB τ)) A).2.1
  have hd : U * A * star U = diagonal fun c => (U * A * star U) c c := hdiag.diagonal_diag.symm
  have hab : (BHFibers.labels (clip L (tB τ)) s).1 ≠ (BHFibers.labels (clip L (tB τ)) t).1 := by
    intro he
    apply hne
    intro i hi
    exact congrFun he ⟨i, hi⟩
  have key := diag_gap hA U hU1 _ hd (by linarith) hgap' hab
  rw [re_sub_of_herm (Ftab_herm P D Z R' bs hH hs τ), hent s (fun _ _ => rfl),
    hent t (fun i hi => (hst i hi).symm)]
  exact key

end Table

/-! ## The gap of the stored tables against the stored `g_B`, through a clock of `𝔚` -/

/-- **The gap invariant of `𝔚`**: for every current core meeting `Λ`, its stored `g_B > 0`, and two labels
in one context of `S ∖ B` that differ on `B` have the energies of its table at least `g_B` apart. -/
def TabGap (x : WSt L) : Prop :=
  ∀ Pc ∈ x.F.cores, (clip L Pc.iv).Nonempty → 0 < (x.gt Pc.iv).2 ∧
    ∀ (k : x.Y.st.aIdx) (K : Finset (Fin L)) (ρ : ℝ), (x.Y.st.atom k).kind = .table K ρ →
      K = clip L Pc.iv → ∀ s t : Config L, (∀ i ∈ clip L Pc.guard \ clip L Pc.iv, s i = t i) →
        ¬ (∀ i ∈ clip L Pc.iv, s i = t i) →
        (x.gt Pc.iv).2 ≤ |((x.Y.st.atom k).op s s).re - ((x.Y.st.atom k).op t t).re|

theorem tabGap_wStep (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (x : WSt L)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hC : ClockH x.F bs) (hT : TabCoh (wPass W x).st x.F)
    (hO : I1TAdmOp.OpH W (wPass W x) x.F bs)
    (hd' : (commitBs (cfg W.par x.Y.st.k) x.F bs).cells.Pairwise (fun c c' => ¬ c.Meets c'))
    (hH : I1WHerm.HermSt (wPass W x).st) (hFC : FC (wPass W x).st)
    (hgap : ∀ q ∈ bs, I1WAgree.GapOK W ω o (wPass W x) q) (h : TabGap x) : TabGap (wStep W D ω o bs x) := by
  have hcell := I1TAdm.cellS_of (L := L) hC hd'
  have hl := I1TAdmOp.birthLoc_of hC hT hO hcell
  have hs := I1TAdmOp.birthSep_of hC hT hO hFC hcell
  have hcores := I1TStepAux.commitBs_cores (cfg W.par x.Y.st.k) bs x.F (bs_notSub hC)
  intro Pc hPc hne
  have hPc' : Pc ∈ (commitBs (cfg W.par x.Y.st.k) x.F bs).cores := hPc
  rw [hcores] at hPc'
  rcases List.mem_append.mp hPc' with h1 | h1
  · obtain ⟨hPcF, hsurv⟩ := List.mem_filter.mp h1
    have hnk : ∀ q ∈ bs, q.2.1 ≠ Pc.iv := by
      intro q hq he
      have := (List.all_eq_true.mp hsurv) q hq
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (he ▸ I1VFrame.iv_sub_refl _)
    have hgt : setGates W ω o (wPass W x) x.gt bs Pc.iv = x.gt Pc.iv :=
      I1TStepAux.setGates_apply W ω o _ bs x.gt Pc.iv hnk
    obtain ⟨hg0, hold⟩ := h Pc hPcF hne
    refine ⟨?_, fun k K ρ hk hK s t hst hst' => ?_⟩
    · show 0 < (setGates W ω o (wPass W x) x.gt bs Pc.iv).2
      rw [hgt]
      exact hg0
    · show (setGates W ω o (wPass W x) x.gt bs Pc.iv).2 ≤ _
      rw [hgt]
      rcases k with ⟨j, hj⟩ | τ
      · rcases j with j0 | ⟨i, hi⟩
        · exact hold j0 K ρ hk hK s t hst hst'
        · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
          cases hk
      · exfalso
        have hK' : AtomKind.table (clip L (tB τ))
            ((stepData W.P D (wPass W x) (cc (commitBs (cfg W.par x.Y.st.k) x.F bs)) bs).rho τ) =
            AtomKind.table K ρ := hk
        obtain ⟨e1, -⟩ := AtomKind.table.inj hK'
        have hm : Pc.iv.Meets (tB τ) := I1UBirth.meets_of_clip (by
          rw [Finset.not_disjoint_iff_nonempty_inter, ← hK, ← e1, Finset.inter_self]
          exact τ.2)
        have hsub : Pc.iv.Sub (tB τ) := hC.absorb _ (List.get_mem _ _) Pc hPcF
          (PP.A2.meets_symm (I1UBirth.meets_mono (PP.A2.meets_symm hm) (hC.K3 Pc hPcF)))
        have := (List.all_eq_true.mp hsurv) _ (List.get_mem bs τ.1)
        rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
        exact this hsub
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h1
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
    let τ : TIx L bs := ⟨i, hne⟩
    have hgt : setGates W ω o (wPass W x) x.gt bs (bs.get i).2.1 = birthGate W ω o (wPass W x) (bs.get i) :=
      I1TStepAux.setGates_at W ω o _ bs x.gt _ hq (B_unique hC τ)
    obtain ⟨hg0, hg1⟩ := hgap _ hq
    refine ⟨?_, fun k K ρ hk hK s t hst hst' => ?_⟩
    · show 0 < (setGates W ω o (wPass W x) x.gt bs (bs.get i).2.1).2
      rw [hgt]
      exact hg0
    · show (setGates W ω o (wPass W x) x.gt bs (bs.get i).2.1).2 ≤ _
      rw [hgt]
      rcases k with ⟨j, hj⟩ | τ'
      · exfalso
        rcases j with j0 | ⟨i0, hi0⟩
        · have hK0 : ((wPass W x).st.atom (.inl j0)).kind = .table K ρ := hk
          refine I1MStep.not_asg_of_none W.P D (wPass W x) _ bs hj ⟨τ, ?_⟩
          rw [I1TStep.asgAtom_table hK0]
          show (K ∩ clip L (bs.get i).2.1).Nonempty
          rw [hK]
          show (clip L (bs.get i).2.1 ∩ clip L (bs.get i).2.1).Nonempty
          rw [Finset.inter_self]
          exact hne
        · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
          cases hk
      · have hK' : AtomKind.table (clip L (tB τ'))
            ((stepData W.P D (wPass W x) (cc (commitBs (cfg W.par x.Y.st.k) x.F bs)) bs).rho τ') =
            AtomKind.table K ρ := hk
        obtain ⟨e1, -⟩ := AtomKind.table.inj hK'
        have hτ' : τ' = τ := tB_eq_of_clip hC (e1.trans hK)
        subst hτ'
        have hgB := Ftab_gap W.P D (wPass W x) _ bs hH hl hs τ (hcell τ) hg0 hg1 s t hst hst'
        show (birthGate W ω o (wPass W x) (bs.get i)).2 ≤ _
        exact le_trans (by show gB W ω o L (wPass W x).st.k (bs.get i).2.2 ≤ _; linarith) hgB

/-! ## Along the rule's own history: (X2), the gap invariant, `CoreOK` -/

section At
variable (P : PX.Params) (par : PP.RegParams) {ω : Disorder} {o : ℤ}

theorem tabGap_at (bp : BoxPar) (ϑ : ℝ → ℝ) (D : Diag L) (hτ : 0 < bp.τ0) (hε : 0 < P.ε) (x : WSt L)
    (Y : GState L) (R : PP.Reg) (hY : x.Y = strip Y) (hFx : x.F = cc R) (h1 : I1WAgree.AllOneSt x)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (hbs : bs = bsG P par (ruleGate bp P ω o) (gpassZ P) Y R)
    {k : ℕ} (hS : Sched P par) (hI : InterWF P ω o (gpassZ P Y).inter) (hp : PendInter P (gpassZ P Y))
    (hR : RInv par Y R) (hwf : PP.WFReg par k R) (hgc : GC R) (hH : GHist P ω o (gpassZ P Y).st)
    (hT : TabCoh x.Y.st x.F) (h : TabGap x) : TabGap (wStep ⟨P, par, bp, ϑ⟩ D ω o bs x) := by
  obtain ⟨xY, xF, xgt⟩ := x
  simp only at hY hFx
  subst hY hFx hbs
  have hF := facts P par (ruleGate bp P ω o) Y R hS hI hp hR
  have hC := clockH_rule P par (ruleGate bp P ω o) Y R hF hwf hgc
  have hO := opH_at P par bp ϑ ⟨strip Y, cc R, xgt⟩ Y R rfl rfl h1 _ rfl hS hI hp hR hwf.k1 hH
  have hreg : commitBs (cfg par Y.st.k) (cc R) (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R) =
      cc (regG P par (ruleGate bp P ω o) (gpassZ P) Y R) :=
    (reg_factor (cfg par Y.st.k) (oracleG P (ruleGate bp P ω o) (gpassZ P) Y R) R).symm
  have hd' : (commitBs (cfg par Y.st.k) (cc R)
      (bsG P par (ruleGate bp P ω o) (gpassZ P) Y R)).cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hreg, cc_cells]
    exact regInv_cells_disjoint hF.wf
  have hW := wPass_eq P par bp ϑ Y R xgt h1
  have hHZ : I1WHerm.HermSt (wPass ⟨P, par, bp, ϑ⟩ ⟨strip Y, cc R, xgt⟩).st := by
    rw [hW]
    exact herm_rule P Y hI
  have hFC : FC (wPass ⟨P, par, bp, ϑ⟩ ⟨strip Y, cc R, xgt⟩).st := by
    rw [hW]
    exact hI.j9.diag
  have hgap : ∀ q ∈ bsG P par (ruleGate bp P ω o) (gpassZ P) Y R,
      I1WAgree.GapOK ⟨P, par, bp, ϑ⟩ ω o (wPass ⟨P, par, bp, ϑ⟩ ⟨strip Y, cc R, xgt⟩) q := by
    rw [hW]
    exact fun q hq => I1WAgree.gapOK_rule_step bp P par ϑ ω o hτ hε Y R hq
  exact tabGap_wStep ⟨P, par, bp, ϑ⟩ D ω o _ _ hC (I1TPass.tabCoh_cpassZ _ _ hT) hO hd' hHZ hFC hgap h

theorem coreAt_at {k : ℕ} (x : WSt L) (Y : GState L) (R : PP.Reg) (hY : x.Y = strip Y)
    (hFx : x.F = cc R) (h1 : I1WAgree.AllOneSt x) (hG : GInv P ω o Y) (hR : RInv par Y R)
    (hwf : PP.WFReg par k R) (hT : TabCoh x.Y.st x.F) (hgap : TabGap x) : CoreAt x := by
  obtain ⟨xY, xF, xgt⟩ := x
  simp only at hY hFx
  subst hY hFx
  intro Q hQ
  obtain ⟨Pc, hPc, rfl⟩ := List.mem_map.mp hQ
  obtain ⟨hPcF, hne⟩ := mem_regIn.mp hPc
  obtain ⟨k, ρ, hk⟩ := hT.ex Pc hPcF hne
  have hsum := tabSum_eq_single ⟨ρ, hk⟩ fun k' hk' => hT.uniq k' k _ hk' ⟨ρ, hk⟩
  obtain ⟨hg0, hgk⟩ := hgap Pc hPcF hne
  have hdiag : (Y.st.atom k).op.IsDiag := hG.wf.j9.diag k
  have hherm : star (Y.st.atom k).op = (Y.st.atom k).op := (hG.wf.j0.atom_herm k).eq
  obtain ⟨Pc0, hPc0, hK0, -, hsupp0⟩ := hR.table k _ ρ hk
  have hPcR : Pc ∈ R.cores := hPcF
  have e0 : Pc = Pc0 := core_eq_of_clip (cores_disj_of_k1 hwf.k1) hPcR hPc0 hK0 hne
  subst e0
  have hχ : (xgt Pc.iv).1 = 1 := h1 _ (List.mem_map.mpr ⟨Pc, hPcF, rfl⟩)
  refine ⟨⟨fun s => ((Y.st.atom k).op s s).re, ?_, ?_, ?_⟩, fun _ => hg0, fun hne1 => absurd hχ hne1⟩
  · show tabSum (strip Y).st (clip L Pc.iv) = _
    rw [hsum]
    show star (Y.st.S : Op L) * (Y.st.atom k).op * (Y.st.S : Op L) = _
    conv_lhs => rw [I1VAlong.herm_diag_eq hdiag hherm]
    rfl
  · intro x y hxy
    show ((Y.st.atom k).op x x).re = ((Y.st.atom k).op y y).re
    rw [CrowdedRun.diagonal_reads hsupp0 x y hxy]
  · intro _ x y hxy hne'
    exact hgk k _ ρ hk rfl x y hxy hne'

end At

section Run
variable (bp : BoxPar) {P : PX.Params} {par : PP.RegParams} {n : Numerics} {C : ℝ} {ω : Disorder}
  {o : ℤ} (plus : Config L) (D : Diag L) (θ0 : ℝ) (K : Count.Consts) (h : SB.Hyp P par n C ω)
  (hSm : P.Small θ0) (hK : P.Compat K) (N : ℕ) (ϑ : ℝ → ℝ) (hϑ : ∀ s, s ≤ 1 / 4 → ϑ s = 1)
  (hτ : 0 < bp.τ0) (hε : 0 < P.ε)
include h hSm hK hϑ hτ hε

omit h hSm hK hϑ hτ hε in
theorem bs_rule (j : ℕ) (hj : j < N) :
    I1OpRun.birthsAt (rH bp P par n ω o plus D N) j =
      bsG (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o) (gpassZ (RT.withRq bp P ω o))
        (rX bp P par n ω o plus D j).1 (rX bp P par n ω o plus D j).2 :=
  I1OpRun.birthsAt_runHist _ _ _ _ _ N j hj

/-- **(X2) `TabCoh` along the rule's own history**, without the split (T5's `tabCoh_cpassZ`,
`tabCoh_opStep` with `clockH_rule`). -/
theorem tabCoh_rRun (j : ℕ) (hj : j ≤ N) :
    TabCoh (rRun bp P par n ω o plus D ϑ N j).Y.st (rRun bp P par n ω o plus D ϑ N j).F := by
  induction j with
  | zero => exact (I1KRun.start_prefix I1FInst.par0 (rW bp P par ω o ϑ) D n (SB.mask n ω) ω o plus
      (rH bp P par n ω o plus D N)).2
  | succ j ih =>
    have hT := ih (by omega)
    obtain ⟨hG, hR, hwf, hS, hI, hp, hH⟩ := inv_rX bp P par n ω o plus D θ0 K h hSm hK j
    have hF := facts (RT.withRq bp P ω o) par (ruleGate bp (RT.withRq bp P ω o) ω o)
      (rX bp P par n ω o plus D j).1 (rX bp P par n ω o plus D j).2 hS hI hp hR
    have hC : ClockH (rRun bp P par n ω o plus D ϑ N j).F (I1OpRun.birthsAt (rH bp P par n ω o plus D N) j) := by
      rw [(ident (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j (by omega)).2.1,
        bs_rule (o := o) bp plus D N j (by omega)]
      exact clockH_rule _ par _ _ _ hF hwf (gc_rX bp P par n ω o plus D j)
    exact tabCoh_opStep D (I1TPass.tabCoh_cpassZ _ _ hT) hC

/-- **The gap invariant along the rule's own history.** -/
theorem tabGap_rRun (j : ℕ) (hj : j ≤ N) : TabGap (rRun bp P par n ω o plus D ϑ N j) := by
  induction j with
  | zero =>
    intro Pc hPc
    have e : (rRun bp P par n ω o plus D ϑ N 0).F.cores = [] := by
      show (cc I1Geom.reg0).cores = []
      rfl
    rw [e] at hPc
    exact absurd hPc List.not_mem_nil
  | succ j ih =>
    obtain ⟨hY, hF, h1⟩ := ident (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j (by omega)
    obtain ⟨-, hR, hwf, hS, hI, hp, hH⟩ := inv_rX bp P par n ω o plus D θ0 K h hSm hK j
    exact tabGap_at (RT.withRq bp P ω o) par bp ϑ D hτ hε _ _ _ hY hF h1 _
      (bs_rule (o := o) bp plus D N j (by omega)) hS hI hp hR hwf
      (gc_rX bp P par n ω o plus D j) hH
      (tabCoh_rRun (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j (by omega)) (ih (by omega))

/-- **T6's `CoreOK` at every clock `≤ N` of `𝔚` along the rule's own history**: the table clause from
(F-c), W12 and (X2) of the rule's state, the gap clause from the gap invariant (the rule's gate), the
frame clause void (every gate is one). -/
theorem coreAt_rule (j : ℕ) (hj : j ≤ N) : CoreAt (rRun bp P par n ω o plus D ϑ N j) := by
  obtain ⟨hY, hF, h1⟩ := ident (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj
  obtain ⟨hG, hR, hwf, -⟩ := inv_rX bp P par n ω o plus D θ0 K h hSm hK j
  exact coreAt_at (RT.withRq bp P ω o) par _ _ _ hY hF h1 hG hR hwf
    (tabCoh_rRun (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj)
    (tabGap_rRun (o := o) bp plus D θ0 K h hSm hK N ϑ hϑ hτ hε j hj)

end Run

end I1MRuleCore
