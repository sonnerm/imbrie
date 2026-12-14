import imbrie.PXSkelDict

/-! # PXSkel · the ledger after the weak pass is dominated by the skeleton's `outInv`

`out_recInv_le`: `Skel.recInv (Weak.out P X).st y p ≤ (skel …).outInv y p`. The unselected part of
`𝒢^w` injects into the skeleton's `W` (`b_k ≤ p_g` from (J4) and `Weak.sel_eq`); a word
`(s; t_1, …, t_m)` maps to the skeleton's word `((g_s, kind), m, t)` (`wordMap`, injective):
`Retained ⇒ AdmFrom` (same bookings), grades equal (`sgrade_eq`), weights equal
(`ofReal` of nonnegative products: (J0), `K_sh ≥ 1`, `C_res ≥ 2`). -/

noncomputable section
open scoped Classical ENNReal
open Finset

namespace PX

open ImbrieModel

variable {L : ℕ}

/-- Seed kinds of the weak pass as seed kinds of the count. -/
def kindOf : Weak.SeedKind → Count.Pass.Kind
  | .unsel => .old
  | .diag => .diag
  | .off => .off
  | .res => .res
  | .long => .long

theorem kindOf_injective : Function.Injective kindOf := by
  intro a b h; cases a <;> cases b <;> first | rfl | simp [kindOf] at h

/-- A word of `𝒢^w` as an index of the skeleton's word sum. -/
def wordMap (P : Params) (X : State L) (w : Weak.Word P X) :
    (X.ord.idx × Count.Pass.Kind) × (Σ m : ℕ, Fin m → Weak.AccIx P X) :=
  ((w.2.1.1.1.1, kindOf w.2.1.1.1.2), ⟨w.1, w.2.1.2⟩)

theorem wordMap_injective (P : Params) (X : State L) : Function.Injective (wordMap P X) := by
  rintro ⟨m, ⟨⟨s, f⟩, h⟩⟩ ⟨m', ⟨⟨s', f'⟩, h'⟩⟩ he
  simp only [wordMap, Prod.mk.injEq, Sigma.mk.inj_iff] at he
  obtain ⟨⟨h1, h2⟩, rfl, h3⟩ := he
  have hf : f = f' := eq_of_heq h3
  subst hf
  have hs : s = s' := Subtype.ext (Prod.ext h1 (kindOf_injective h2))
  subst hs
  rfl

/-- The summand of `Count.Pass.wordInv`, on the product index. -/
def wordTerm {Site : Type} {K : Count.Consts} (S : Count.Pass Site K) (y : Site) (p : ℕ)
    (z : (S.Rec × Count.Pass.Kind) × (Σ m : ℕ, Fin m → S.Sh)) : ℝ≥0∞ :=
  if 1 ≤ z.2.1 ∧ S.AdmFrom (S.seedBook z.1) z.2.2 ∧ S.ranchor z.1.1 = y ∧
      S.rgrade z.1.1 + ∑ i, S.sgrade (z.2.2 i) = p
    then Count.Pass.cm z.2.1 * S.seedWeight z.1 * ∏ i, S.sweight (z.2.2 i) else 0

theorem wordInv_eq_tsum {Site : Type} {K : Count.Consts} (S : Count.Pass Site K) (y : Site)
    (p : ℕ) : S.wordInv y p = ∑' z, wordTerm S y p z := by
  rw [ENNReal.tsum_prod']
  unfold Count.Pass.wordInv
  refine tsum_congr fun sd => ?_
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype]
  rfl

theorem ofReal_list_prod (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) :
    ENNReal.ofReal l.prod = (l.map ENNReal.ofReal).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons]
    rw [ENNReal.ofReal_mul (h a List.mem_cons_self),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem oWeight_pair {X : State L} (u : ShellIx X.aIdx) :
    Count.oWeight (fun d : PosIx X => ENNReal.ofReal (X.atom d.1).weight) (optConn u.conns) *
      Count.oWeight (fun d : PosIx X => ENNReal.ofReal (X.atom d.1).weight) (optConn u.conns.tail) =
      (u.conns.map fun j => ENNReal.ofReal (X.atom j).weight).prod := by
  cases u <;> simp [ShellIx.conns, oWeight_optConn_cons, optConn_nil]

section Out
variable (P : Params) (ω : Disorder) (o : ℤ) (K : Count.Consts) {X : State L}
  (hP : P.Valid) (hK : P.Compat K) (h0 : J0 ω o X) (h2 : J2 X) (h3 : J3 P X) (h4 : J4 P X)

theorem skel_sgrade (t : Weak.AccIx P X) :
    (skel P ω o K X hP hK h0 h2 h3 h4).sgrade t = Weak.tGrade P X t.1.1 t.1.2 :=
  sgrade_eq X t.1.1 t.1.2

theorem skel_sweight (t : Weak.AccIx P X) :
    (skel P ω o K X hP hK h0 h2 h3 h4).sweight t = ENNReal.ofReal (Weak.tWeight P X t.1.1 t.1.2) := by
  have hKs : 0 ≤ P.Ksh := by linarith [hP.Ksh]
  have hw := (h0.ord t.1.1).2.2.le
  have hl : ∀ x ∈ t.1.2.conns.map (fun j => (X.atom j).weight), 0 ≤ x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact (WeakA.atom_weight_pos ω o h0 j).le
  have hδ0 := hP.δaux_pos.le
  set r := (X.ord.entry t.1.1).grade - Weak.reset P X t.1.1 with hr
  have hδ : (if P.kc = ⊤ then (0 : ENNReal) else ENNReal.ofReal P.δaux) ^ r =
      ENNReal.ofReal (P.δaux ^ r) := by
    split_ifs with h
    · rw [hr, Weak.reset_of_top P X h, Nat.sub_self, pow_zero, pow_zero, ENNReal.ofReal_one]
    · rw [ENNReal.ofReal_pow hδ0]
  unfold Count.Pass.sweight Weak.tWeight
  show ENNReal.ofReal K.Ksh * (if P.kc = ⊤ then (0 : ENNReal) else ENNReal.ofReal P.δaux) ^ r *
      ENNReal.ofReal (X.ord.entry t.1.1).weight *
      Count.oWeight (fun d : PosIx X => ENNReal.ofReal (X.atom d.1).weight) (optConn t.1.2.conns) *
      Count.oWeight (fun d : PosIx X => ENNReal.ofReal (X.atom d.1).weight)
        (optConn t.1.2.conns.tail) = _
  rw [hδ, mul_assoc _ (Count.oWeight _ _), oWeight_pair,
    ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hKs (pow_nonneg hδ0 r)) hw),
    ENNReal.ofReal_mul (mul_nonneg hKs (pow_nonneg hδ0 r)),
    ENNReal.ofReal_mul hKs, ofReal_list_prod _ hl, List.map_map, hK.2.2.1]
  rfl

theorem skel_seedBook (s : Weak.Seed P X) :
    (skel P ω o K X hP hK h0 h2 h3 h4).seedBook (s.1.1, kindOf s.1.2) = Weak.sBook P X s := by
  rcases s with ⟨⟨g, κ⟩, hv⟩
  cases κ <;> rfl

theorem skel_seedWeight (hG : X.GradedFinite) (s : Weak.Seed P X) :
    (skel P ω o K X hP hK h0 h2 h3 h4).seedWeight (s.1.1, kindOf s.1.2) =
      ENNReal.ofReal (Weak.sWeight P X s) := by
  rcases s with ⟨⟨g, κ⟩, hv⟩
  have hw := (h0.ord g).2.2.le
  cases κ with
  | unsel =>
    have hv' : g ∉ Weak.sel P X := hv
    have hb : P.b X.k ≤ (X.ord.entry g).grade := by
      by_contra hlt
      exact hv' ((Weak.sel_eq P X hG g).2 ⟨h4.ord g, not_le.1 hlt⟩)
    show (skel P ω o K X hP hK h0 h2 h3 h4).seedWeight (g, .old) = _
    simp only [Count.Pass.seedWeight]
    split_ifs with hc
    · rfl
    · exact absurd hb hc
  | diag =>
    have hv' : g ∈ Weak.short P X := hv
    have hs := WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hv')
    have hl := WeakA.not_long_of_short P hv'
    show (skel P ω o K X hP hK h0 h2 h3 h4).seedWeight (g, .diag) = _
    simp only [Count.Pass.seedWeight]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hs, decide_eq_false hl⟩ hc
  | off =>
    have hv' : g ∈ Weak.short P X := hv
    have hs := WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hv')
    have hl := WeakA.not_long_of_short P hv'
    show (skel P ω o K X hP hK h0 h2 h3 h4).seedWeight (g, .off) = _
    simp only [Count.Pass.seedWeight]
    split_ifs with hc
    · show _ = ENNReal.ofReal (2 * (X.ord.entry g).weight)
      rw [ENNReal.ofReal_mul (by norm_num)]
      simp [skel]
    · exact absurd ⟨hs, decide_eq_false hl⟩ hc
  | res =>
    have hv' : g ∈ Weak.short P X := hv.1
    have hs := WeakA.mem_selSet_of_mem_sel P (WeakA.mem_short_sel P hv')
    have hl := WeakA.not_long_of_short P hv'
    show (skel P ω o K X hP hK h0 h2 h3 h4).seedWeight (g, .res) = _
    simp only [Count.Pass.seedWeight]
    split_ifs with hc
    · show _ = ENNReal.ofReal (Weak.Rweight P X g)
      unfold Weak.Rweight
      rw [ite_neg' hl]
      show ENNReal.ofReal (K.Cres * (1 + ((X.ord.entry g).grade : ℝ)) ^ 5) *
        ENNReal.ofReal (X.ord.entry g).weight = _
      rw [hK.2.2.2.1, ← ENNReal.ofReal_mul (by have := hP.Cres; positivity)]
    · exact absurd ⟨hs, decide_eq_false hl⟩ hc
  | long =>
    have hv' : g ∈ Weak.long P X := hv.1
    have hs := WeakA.mem_selSet_of_mem_sel P (mem_filter.1 hv').1
    have hl : Weak.IsLong P X g := (mem_filter.1 hv').2
    show (skel P ω o K X hP hK h0 h2 h3 h4).seedWeight (g, .long) = _
    simp only [Count.Pass.seedWeight]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hs, decide_eq_true hl⟩ hc

theorem adm_of_retained (s : Weak.Seed P X) {m : ℕ} (f : Fin m → Weak.AccIx P X)
    (h : Weak.Retained P X s f) :
    (skel P ω o K X hP hK h0 h2 h3 h4).AdmFrom (Weak.sBook P X s) f := by
  intro i
  obtain ⟨c, hc⟩ := h i
  obtain ⟨hc1, hc2⟩ := mem_inter.1 hc
  refine ⟨c, hc1, ?_⟩
  rcases mem_union.1 hc2 with h | h
  · exact Or.inl h
  · obtain ⟨j, hj, hcj⟩ := mem_biUnion.1 h
    exact Or.inr ⟨j, (mem_filter.1 hj).2, hcj⟩

theorem sWeight_nonneg (hP : P.Valid) (h0 : J0 ω o X) (s : Weak.Seed P X) :
    0 ≤ Weak.sWeight P X s := by
  have hw := (h0.ord s.1.1).2.2.le
  unfold Weak.sWeight
  split
  · positivity
  · exact (WeakA.Rweight_pos P ω o hP h0 _).le
  · exact hw

theorem word_term_le (hG : X.GradedFinite) (y : Fin L) (p : ℕ) (w : Weak.Word P X) :
    (if (X.ord.entry w.2.1.1.1.1).anchor = y ∧ Weak.wGrade P X w = p then
      ENNReal.ofReal (Weak.wWeight P X w) else 0) ≤
      wordTerm (skel P ω o K X hP hK h0 h2 h3 h4) y p (wordMap P X w) := by
  rcases w with ⟨m, ⟨⟨s, f⟩, hm, hret⟩⟩
  split_ifs with hc
  · unfold wordTerm
    have hgr : (X.ord.entry s.1.1).grade +
        ∑ i, (skel P ω o K X hP hK h0 h2 h3 h4).sgrade (f i) = p := by
      rw [← hc.2]
      simp only [skel_sgrade]
      rfl
    have hadm := adm_of_retained P ω o K hP hK h0 h2 h3 h4 s f hret
    rw [← skel_seedBook P ω o K hP hK h0 h2 h3 h4 s] at hadm
    split_ifs with hc'
    swap
    · exact absurd ⟨hm, hadm, hc.1, hgr⟩ hc'
    refine le_of_eq ?_
    have e1 := skel_seedWeight P ω o K hP hK h0 h2 h3 h4 hG s
    have e2 : ∏ i, (skel P ω o K X hP hK h0 h2 h3 h4).sweight (f i) =
        ∏ i, ENNReal.ofReal (Weak.tWeight P X (f i).1.1 (f i).1.2) :=
      Finset.prod_congr rfl fun i _ => skel_sweight P ω o K hP hK h0 h2 h3 h4 (f i)
    simp only [wordMap]
    erw [e1, e2]
    unfold Weak.wWeight
    have h1 : (0 : ℝ) ≤ 2 ^ m / (m.factorial : ℝ) := by positivity
    rw [ENNReal.ofReal_mul (mul_nonneg h1 (sWeight_nonneg P ω o hP h0 _)),
      ENNReal.ofReal_mul h1, ENNReal.ofReal_prod_of_nonneg fun i _ =>
        (WeakA.tWeight_pos P ω o hP h0 _ _).le]
    rfl
  · exact bot_le

/-- **The ledger after the weak pass is dominated by the skeleton's `outInv`** (6.28's input). -/
theorem out_recInv_le (hG : X.GradedFinite) (y : Fin L) (p : ℕ) :
    Skel.recInv (Weak.out P X).st y p ≤ (skel P ω o K X hP hK h0 h2 h3 h4).outInv y p := by
  unfold Skel.recInv
  show (∑' i : {i // i ∉ Weak.sel P X} ⊕ Weak.Word P X,
    (if ((Weak.ordW P X).entry i).anchor = y ∧ ((Weak.ordW P X).entry i).grade = p then
      ENNReal.ofReal ((Weak.ordW P X).entry i).weight else 0)) ≤ _
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  unfold Count.Pass.outInv
  gcongr
  · -- the unselected records `W`
    unfold Count.Pass.oldInv
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _)
    have hb : P.b X.k ≤ (X.ord.entry i.1).grade := by
      by_contra hlt
      exact i.2 ((Weak.sel_eq P X hG i.1).2 ⟨h4.ord i.1, not_le.1 hlt⟩)
    split_ifs with h1 h2 <;> first | exact le_rfl | exact bot_le | exact absurd ⟨hb, h1⟩ h2
  · -- the words
    rw [wordInv_eq_tsum]
    exact le_trans (ENNReal.tsum_le_tsum fun w => word_term_le P ω o K hP hK h0 h2 h3 h4 hG y p w)
      (ENNReal.tsum_comp_le_tsum_of_injective (wordMap_injective P X) _)

end Out

end PX
