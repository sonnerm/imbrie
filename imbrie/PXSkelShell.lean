import imbrie.PXShellB
import imbrie.PXInvWeakA

/-! # PXSkel · T2(c), T2(e) and the base bound under (J0), (J2), (J3), (J4) only

The frozen `T2c`, `T2e` (`PXShellB`) and `weak_base_card` (`PXInvWeakA`) take `WellFormed`
(and the latter `UnitBox`, `NoPending` through a section `include`), but read only (J0), (J2),
(J3), (J4). The skeleton `PX.skel` takes exactly those clauses, so the three proofs are copied
here with the hypotheses they read (proof text unchanged up to the hypothesis names). -/

noncomputable section
open scoped Classical
open Finset

namespace PX

open ImbrieModel

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

theorem pos_facts' {X : State L} (h0 : J0 ω o X) (h3 : J3 P X) {i : X.ord.idx} {j : X.aIdx}
    (hj : j ∈ Weak.conn X i) :
    ∃ p, (X.atom j).grade = p ∧ 1 ≤ p ∧ (X.atom j).book.card ≤ P.s * p := by
  simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hj
  obtain ⟨p, x, α, I0, hk⟩ := hj.1
  exact ⟨p, by simp [Atom.grade, hk], (h0.pos j p x α I0 hk).1, h3.pos j p x α I0 hk⟩

theorem book_union' {X : State L} (h2 : J2 X) (h3 : J3 P X) (i : X.ord.idx) (n : ℕ)
    (hn : (X.ord.entry i).book.card ≤ P.s * n) :
    ∀ cs : List X.aIdx, (∀ j ∈ cs, j ∈ Weak.conn X i) →
      X.part.IsBooking ((X.ord.entry i).book ∪ (cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅) ∧
      ((X.ord.entry i).book ∪ (cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅).card ≤
        P.s * (n + (cs.map fun j => (X.atom j).grade).sum) := by
  have hbk := (h2.ord i).2.2
  have hPb : (Weak.frame X i).P = (X.ord.entry i).book := X.pvFrame_P hbk
  intro cs
  induction cs with
  | nil =>
    intro _
    simp only [List.map_nil, List.foldr_nil, union_empty, List.sum_nil, add_zero]
    exact ⟨hbk, hn⟩
  | cons j cs ih =>
    intro hcs
    obtain ⟨ih1, ih2⟩ := ih (fun k hk => hcs k (List.mem_cons_of_mem _ hk))
    have hjc := hcs j List.mem_cons_self
    simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hjc
    obtain ⟨⟨p, x, α, I0, hk⟩, m, hm, hmP⟩ := hjc
    have hjb := (h2.pos j p x α I0 hk).2.2.1
    have hj3 := h3.pos j p x α I0 hk
    have hgr : (X.atom j).grade = p := by simp [Atom.grade, hk]
    have hmb : m ∈ (X.ord.entry i).book := by rw [← hPb]; exact hmP
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, hgr]
    generalize ((cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅) = F' at ih1 ih2 ⊢
    have heq : (X.ord.entry i).book ∪ ((X.atom j).book ∪ F') =
        ((X.ord.entry i).book ∪ F') ∪ (X.atom j).book := by
      rw [union_comm (X.atom j).book F', union_assoc]
    rw [heq]
    refine ⟨⟨ih1.1.mono (subset_union_left), ival_union ih1.2 hjb.2 ⟨m, ?_⟩⟩, ?_⟩
    · exact mem_inter.mpr ⟨mem_union_left _ hmb, hm⟩
    · calc _ ≤ ((X.ord.entry i).book ∪ F').card + (X.atom j).book.card := card_union_le _ _
        _ ≤ _ := by
          have : P.s * (n + ((cs.map fun j => (X.atom j).grade).sum)) + P.s * p
            = P.s * (n + (p + (cs.map fun j => (X.atom j).grade).sum)) := by ring
          omega

/-- `T2c` from (J2), (J3). -/
theorem T2c' {X : State L} (h2 : J2 X) (h3 : J3 P X) {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) :
    X.part.IsBooking (Weak.tBook X i t) ∧ (Weak.tBook X i t).card ≤ P.s * Weak.tGrade P X i t :=
  book_union' P h2 h3 i (Weak.reset P X i) (Weak.card_book_le_reset P X i (h3.ord i)) t.conns
    fun _ hj => conns_mem ht hj

theorem T2e' {X : State L} (hP : P.Valid) (h0 : J0 ω o X) (h3 : J3 P X) (i : X.ord.idx)
    (cs : List X.aIdx) :
    (((Weak.shells X i).filter fun t => t.conns = cs).card : ℝ) ≤
      P.Ke * ((X.ord.entry i).grade + (cs.map fun j => (X.atom j).grade).sum + 1) ^ 2 := by
  have hs3 : (3 : ℝ) ≤ P.s := by exact_mod_cast hP.three_le_s
  have hKe : 0 ≤ P.Ke := by unfold Params.Ke; positivity
  set g := (X.ord.entry i).grade with hg
  rcases (Weak.shells X i).filter (fun t => t.conns = cs) |>.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
  · rw [h]; simp only [card_empty, Nat.cast_zero]; positivity
  have hmem : ∀ t ∈ (Weak.shells X i).filter (fun t => t.conns = cs),
      t ∈ Weak.shells X i ∧ t.conns = cs := fun t ht => mem_filter.mp ht
  have hcon : ∀ j ∈ cs, j ∈ Weak.conn X i := by
    obtain ⟨h1, h2⟩ := hmem t0 ht0
    exact fun j hj => conns_mem h1 (h2 ▸ hj)
  rcases cs with _ | ⟨j, _ | ⟨k, _ | ⟨m, cs⟩⟩⟩
  · -- no connector: only the base
    have : (Weak.shells X i).filter (fun t => t.conns = []) ⊆ {ShellIx.base} := by
      intro t ht
      obtain ⟨-, h2⟩ := hmem t ht
      cases t <;> simp_all [ShellIx.conns]
    have h1 := card_le_card this
    rw [card_singleton] at h1
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
    have h3 : (1 : ℝ) ≤ ((g : ℝ) + 0 + 1) ^ 2 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) g])
    have h4 : (((Weak.shells X i).filter (fun t => t.conns = [])).card : ℝ) ≤ 1 := by
      exact_mod_cast h1
    unfold Params.Ke
    have h5 : (1 : ℝ) ≤ 3 * (P.s : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (P.s : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      linarith
    exact h4.trans (one_le_mul_of_one_le_of_one_le h5 h3)
  · -- one connector
    obtain ⟨pj, hgr, hp1, hb⟩ := pos_facts' P ω o h0 h3 (hcon j List.mem_cons_self)
    have hsub : (Weak.shells X i).filter (fun t => t.conns = [j]) ⊆
        (((Lset X i j).image fun l => ShellIx.oneL l j) ∪ ((Rset X i j).image fun r => ShellIx.oneR r j)) ∪
        ((Lset X i j ×ˢ Rset X i j).image fun x => ShellIx.mixD x.1 x.2 j) := by
      intro t ht
      obtain ⟨h1, h2⟩ := hmem t ht
      have h3 := shellOK_of_mem h1
      cases t with
      | base => simp [ShellIx.conns] at h2
      | oneL l j' =>
        simp only [ShellIx.conns, List.cons.injEq, and_true] at h2; subst h2
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨l, h3, rfl⟩))
      | oneR r j' =>
        simp only [ShellIx.conns, List.cons.injEq, and_true] at h2; subst h2
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨r, h3, rfl⟩))
      | mixD l r j' =>
        simp only [ShellIx.conns, List.cons.injEq, and_true] at h2; subst h2
        exact mem_union_right _ (mem_image.mpr ⟨(l, r), mem_product.mpr h3, rfl⟩)
      | mixBC l r j' k' => simp [ShellIx.conns] at h2
      | mixBE l r j' k' => simp [ShellIx.conns] at h2
    have hc := card_le_card hsub
    have hc2 : (((Weak.shells X i).filter (fun t => t.conns = [j])).card) ≤
        (Lset X i j).card + (Rset X i j).card + (Lset X i j).card * (Rset X i j).card := by
      refine hc.trans ?_
      refine (card_union_le _ _).trans ?_
      refine add_le_add ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
        (card_image_le.trans (by rw [card_product]))
    have ha := (card_Lset_le X i j).trans hb
    have hb' := (card_Rset_le X i j).trans hb
    have hR : (((Weak.shells X i).filter (fun t => t.conns = [j])).card : ℝ) ≤
        (P.s * pj : ℕ) + (P.s * pj : ℕ) + ((P.s * pj : ℕ) : ℝ) * (P.s * pj : ℕ) := by
      have : ((Weak.shells X i).filter (fun t => t.conns = [j])).card ≤
          P.s * pj + P.s * pj + (P.s * pj) * (P.s * pj) :=
        hc2.trans (add_le_add (add_le_add ha hb') (Nat.mul_le_mul ha hb'))
      exact_mod_cast this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hgr, add_zero]
    push_cast at hR
    have hm : (1 : ℝ) ≤ P.s * pj :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hp1)
    have hpG : (pj : ℝ) ≤ g + pj + 1 := by
      have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
      linarith
    have hsq : ((P.s : ℝ) * pj) ^ 2 ≤ (P.s : ℝ) ^ 2 * ((g : ℝ) + pj + 1) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hpG 2) (sq_nonneg _)
    unfold Params.Ke
    have h2m : (P.s : ℝ) * pj ≤ ((P.s : ℝ) * pj) * ((P.s : ℝ) * pj) :=
      le_mul_of_one_le_right (by linarith) hm
    have hsq' : ((P.s : ℝ) * pj) * ((P.s : ℝ) * pj) ≤ (P.s : ℝ) ^ 2 * ((g : ℝ) + pj + 1) ^ 2 := by
      rw [← sq]; exact hsq
    linarith
  · -- two connectors
    obtain ⟨pj, hgj, hpj, hbj⟩ := pos_facts' P ω o h0 h3 (hcon j (by simp))
    obtain ⟨pk, hgk, hpk, hbk⟩ := pos_facts' P ω o h0 h3 (hcon k (by simp))
    have hsub : (Weak.shells X i).filter (fun t => t.conns = [j, k]) ⊆
        ((Lset X i k ×ˢ Rset X i j).image fun x => ShellIx.mixBC x.1 x.2 j k) ∪
        ((Lset X i k ×ˢ Rset X i j).image fun x => ShellIx.mixBE x.1 x.2 j k) := by
      intro t ht
      obtain ⟨h1, h2⟩ := hmem t ht
      have h3 := shellOK_of_mem h1
      cases t with
      | base => simp [ShellIx.conns] at h2
      | oneL l j' => simp [ShellIx.conns] at h2
      | oneR r j' => simp [ShellIx.conns] at h2
      | mixD l r j' => simp [ShellIx.conns] at h2
      | mixBC l r j' k' =>
        simp only [ShellIx.conns, List.cons.injEq, and_true] at h2; obtain ⟨rfl, rfl⟩ := h2
        exact mem_union_left _ (mem_image.mpr ⟨(l, r), mem_product.mpr ⟨h3.2, h3.1⟩, rfl⟩)
      | mixBE l r j' k' =>
        simp only [ShellIx.conns, List.cons.injEq, and_true] at h2; obtain ⟨rfl, rfl⟩ := h2
        exact mem_union_right _ (mem_image.mpr ⟨(l, r), mem_product.mpr ⟨h3.2, h3.1⟩, rfl⟩)
    have hc := card_le_card hsub
    have hc2 : (((Weak.shells X i).filter (fun t => t.conns = [j, k])).card) ≤
        (Lset X i k).card * (Rset X i j).card + (Lset X i k).card * (Rset X i j).card := by
      refine hc.trans ((card_union_le _ _).trans ?_)
      refine add_le_add (card_image_le.trans (by rw [card_product]))
        (card_image_le.trans (by rw [card_product]))
    have ha := (card_Lset_le X i k).trans hbk
    have hb' := (card_Rset_le X i j).trans hbj
    have hR : (((Weak.shells X i).filter (fun t => t.conns = [j, k])).card : ℝ) ≤
        2 * (((P.s : ℝ) * pk) * ((P.s : ℝ) * pj)) := by
      have : ((Weak.shells X i).filter (fun t => t.conns = [j, k])).card ≤
          2 * ((P.s * pk) * (P.s * pj)) := by
        have := Nat.mul_le_mul ha hb'
        omega
      exact_mod_cast this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hgj, hgk, add_zero]
    have h1j : (1 : ℝ) ≤ pj := by exact_mod_cast hpj
    have h1k : (1 : ℝ) ≤ pk := by exact_mod_cast hpk
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have hsq : (pk : ℝ) * pj ≤ ((g : ℝ) + (pj + pk) + 1) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hs0 : (0 : ℝ) ≤ P.s := by linarith
    unfold Params.Ke
    have : 2 * (((P.s : ℝ) * pk) * ((P.s : ℝ) * pj)) = 2 * (P.s : ℝ) ^ 2 * (pk * pj) := by ring
    rw [this] at hR
    have h2 : (0 : ℝ) ≤ (P.s : ℝ) ^ 2 := by positivity
    push_cast
    have h4 : (0 : ℝ) ≤ (P.s : ℝ) ^ 2 * ((g : ℝ) + (pj + pk) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hsq h2
    linarith
  · -- more than two: impossible
    exfalso
    obtain ⟨h1, h2⟩ := hmem t0 ht0
    cases t0 <;> simp [ShellIx.conns] at h2


theorem layer_booking' {X : State L} (hP : P.Valid) (h0 : J0 ω o X) (h2 : J2 X) (h3 : J3 P X)
    (h4 : J4 P X) {i : X.ord.idx} (hsel : P.a X.k ≤ (X.ord.entry i).grade)
    {K : Finset (Fin X.part.n)} (hK : X.part.IsBooking K) :
    X.part.IsBooking (Weak.layer X K) ∧
      (Weak.layer X K).card ≤ K.card + 2 * (P.s * (X.ord.entry i).grade - 1) := by
  have hg : 1 ≤ (X.ord.entry i).grade := (h0.ord i).2.1
  have hm : 1 ≤ P.s * (X.ord.entry i).grade := by
    have := hP.three_le_s
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have := WeakA.ival_union K hK.2 hK.1
    (Finset.univ.filter fun j : X.aIdx => (X.atom j).IsPos ∧ ((X.atom j).book ∩ K).Nonempty)
    (fun j => (X.atom j).book) (P.s * (X.ord.entry i).grade) hm (by
      intro j hj
      obtain ⟨⟨p, x, α, I0, hk⟩, hne⟩ := (Finset.mem_filter.1 hj).2
      obtain ⟨_, _, hb, _, _⟩ := h2.pos j p x α I0 hk
      refine ⟨hb.2, hne, ?_⟩
      have h1 := h3.pos j p x α I0 hk
      have h2 := h4.pos j p x α I0 hk
      have h3 : p ≤ (X.ord.entry i).grade := (h2.trans_le hsel).le
      exact h1.trans (Nat.mul_le_mul_left _ h3))
  refine ⟨⟨?_, this.1⟩, this.2⟩
  obtain ⟨k, hk⟩ := hK.1
  exact ⟨k, Finset.mem_union_left _ hk⟩

/-! ### Hermiticity -/

/-- `weak_base_card` from (J0), (J2), (J3), (J4) and the floor of `g` only. -/
theorem base_card' {X : State L} (hP : P.Valid) (h0 : J0 ω o X) (h2 : J2 X) (h3 : J3 P X)
    (h4 : J4 P X) (i : X.ord.idx) (hsel : P.a X.k ≤ (X.ord.entry i).grade) :
    X.part.IsBooking (Weak.base X i) ∧ (Weak.base X i).card ≤ 10 * P.s * (X.ord.entry i).grade := by
  have hb0 : X.part.IsBooking (X.ord.entry i).book := (h2.ord i).2.2
  have h1 := layer_booking' P ω o hP h0 h2 h3 h4 hsel hb0
  have h2' := layer_booking' P ω o hP h0 h2 h3 h4 hsel h1.1
  have h3' := h3.ord i
  refine ⟨h2'.1, ?_⟩
  unfold Weak.base
  have h4' : 10 * P.s * (X.ord.entry i).grade = 10 * (P.s * (X.ord.entry i).grade) := by ring
  rw [h4']
  generalize P.s * (X.ord.entry i).grade = N at *
  omega

end PX
