import imbrie.PXStrong

/-! # PX · T2b (support), T2c, T2e -/

set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open Finset

namespace PX

open MBL ImbrieModel

section ShellB

variable {L : ℕ} (P : Params) (ω : Disorder) (o : ℤ)

@[simp] theorem frame_sup {X : State L} (i : X.ord.idx) (j : X.aIdx) :
    ((Weak.frame X i).atom j).sup = (X.atom j).book := rfl

theorem shell_local {X : State L} (i : X.ord.idx) (t : ShellIx X.aIdx)
    (hPb : (Weak.frame X i).P = (X.ord.entry i).book)
    (hW : PV.Local (Weak.frame X i).P (Transfer.lift X.part (Weak.goff X i)))
    (hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book) :
    PV.Local (Weak.tBook X i t) (t.pv (Weak.frame X i) (Weak.fd P X i)
      (Transfer.lift X.part (Weak.goff X i))) := by
  have hF : (Weak.frame X i).P = (Weak.frame X i).win 0 0 := rfl
  cases t with
  | base =>
    have h := (Weak.frame X i).phi_local hW (Weak.fd P X i) 0 0
    rw [← hF] at h
    exact h.mono (hPb.subset.trans subset_union_left)
  | oneL l j =>
    have h := (Weak.frame X i).oneL_local hW (Weak.fd P X i) l (j := j) (hc j List.mem_cons_self)
    exact h.mono (union_subset_union hPb.subset subset_union_left)
  | oneR r j =>
    have h := (Weak.frame X i).oneR_local hW (Weak.fd P X i) r (j := j) (hc j List.mem_cons_self)
    exact h.mono (union_subset_union hPb.subset subset_union_left)
  | mixD l r j =>
    have h := (Weak.frame X i).mixD_local hW (Weak.fd P X i) l r (j := j) (hc j List.mem_cons_self)
    exact h.mono (union_subset_union hPb.subset subset_union_left)
  | mixBC l r j k =>
    have h := (Weak.frame X i).mixBC_local hW (Weak.fd P X i) l r (j := j) (k := k)
      (hc j List.mem_cons_self) (hc k (List.mem_cons_of_mem _ List.mem_cons_self))
    exact h.mono (union_subset
      (union_subset (hPb.subset.trans subset_union_left)
        (subset_union_left.trans (subset_union_right.trans subset_union_right)))
      (subset_union_left.trans subset_union_right))
  | mixBE l r j k =>
    have h := (Weak.frame X i).mixBE_local hW (Weak.fd P X i) l r (j := j) (k := k)
      (hc j List.mem_cons_self) (hc k (List.mem_cons_of_mem _ List.mem_cons_self))
    exact h.mono (union_subset
      (union_subset (hPb.subset.trans subset_union_left)
        (subset_union_left.trans (subset_union_right.trans subset_union_right)))
      (subset_union_left.trans subset_union_right))

theorem conns_mem {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i)
    {j : X.aIdx} (hj : j ∈ t.conns) : j ∈ Weak.conn X i := by
  unfold Weak.shells ShellIx.admissible at ht
  simp only [mem_union, mem_image, mem_filter, mem_product, mem_singleton] at ht
  rcases ht with (((((h | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
    ⟨x, hx, rfl⟩)
  · subst h; cases hj
  · rcases List.mem_singleton.mp hj with rfl; exact hx.1.2
  · rcases List.mem_singleton.mp hj with rfl; exact hx.1.2
  · rcases List.mem_singleton.mp hj with rfl; exact hx.1.2.2
  · rcases List.mem_pair.mp hj with rfl | rfl
    · exact hx.1.2.2.1
    · exact hx.1.2.2.2
  · rcases List.mem_pair.mp hj with rfl | rfl
    · exact hx.1.2.2.1
    · exact hx.1.2.2.2

theorem antisym_supp {S : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) :
    MFI.SupportedOn S (antisym A) := by
  intro j hj Q
  have h1 := h j hj Q
  have h2 : Commute (siteOp j Q) (star A) := (IntervalAverage.SupportedOn.star' h) j hj Q
  unfold antisym
  exact ((h1.sub_right h2).smul_right _)

theorem goff_supp {X : State L} (hX : WellFormed P ω o X) (i : X.ord.idx) :
    MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (Weak.goff X i) := by
  have h := (hX.j2.ord i).1
  have hd := CrowdedRun.diagonal_supported h
  intro j hj Q
  exact (h j hj Q).sub_right (hd j hj Q)

theorem ival_union {n : ℕ} {S T : Finset (Fin n)} (hS : PV.IsIval S) (hT : PV.IsIval T)
    (h : (S ∩ T).Nonempty) : PV.IsIval (S ∪ T) := by
  obtain ⟨m, hm⟩ := h
  rw [mem_inter] at hm
  intro a b i ha hb hai hib
  rw [mem_union] at ha hb ⊢
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (hS a b i ha hb hai hib)
  · rcases le_total i m with h1 | h1
    · exact Or.inl (hS a m i ha hm.1 hai h1)
    · exact Or.inr (hT m b i hm.2 hb h1 hib)
  · rcases le_total i m with h1 | h1
    · exact Or.inr (hT a m i ha hm.2 hai h1)
    · exact Or.inl (hS m b i hm.1 hb h1 hib)
  · exact Or.inr (hT a b i ha hb hai hib)

theorem book_union {X : State L} (hX : WellFormed P ω o X) (i : X.ord.idx) (n : ℕ)
    (hn : (X.ord.entry i).book.card ≤ P.s * n) :
    ∀ cs : List X.aIdx, (∀ j ∈ cs, j ∈ Weak.conn X i) →
      X.part.IsBooking ((X.ord.entry i).book ∪ (cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅) ∧
      ((X.ord.entry i).book ∪ (cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅).card ≤
        P.s * (n + (cs.map fun j => (X.atom j).grade).sum) := by
  have hbk := (hX.j2.ord i).2.2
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
    have hjb := (hX.j2.pos j p x α I0 hk).2.2.1
    have hj3 := hX.j3.pos j p x α I0 hk
    have hgr : (X.atom j).grade = p := by simp only [Atom.grade, hk]
    have hmb : m ∈ (X.ord.entry i).book := by rw [← hPb]; exact hmP
    simp only [List.map_cons, List.foldr_cons, List.sum_cons, hgr]
    generalize ((cs.map fun j => (X.atom j).book).foldr (· ∪ ·) ∅) = F' at ih1 ih2 ⊢
    rw [union_comm (X.atom j).book F', ← union_assoc]
    refine ⟨⟨ih1.1.mono (subset_union_left), ival_union ih1.2 hjb.2 ⟨m, ?_⟩⟩, ?_⟩
    · exact mem_inter.mpr ⟨mem_union_left _ hmb, hm⟩
    · refine (card_union_le _ _).trans ((add_le_add ih2 hj3).trans ?_)
      rw [← Nat.mul_add, Nat.add_assoc, Nat.add_comm ((cs.map fun j => (X.atom j).grade).sum) p]

/-- cells `l` at which the connector `j` reads the new left cell. -/
def Lset (X : State L) (i : X.ord.idx) (j : X.aIdx) : Finset ℕ :=
  (range (Weak.frame X i).p).filter fun l =>
    ∃ x ∈ (X.atom j).book, x.val + l + 1 = (Weak.frame X i).p

/-- cells `r` at which the connector `j` reads the new right cell. -/
def Rset (X : State L) (i : X.ord.idx) (j : X.aIdx) : Finset ℕ :=
  (range (X.part.n - 1 - (Weak.frame X i).q)).filter fun r =>
    ∃ x ∈ (X.atom j).book, x.val = (Weak.frame X i).q + r + 1

theorem card_Lset_le (X : State L) (i : X.ord.idx) (j : X.aIdx) :
    (Lset X i j).card ≤ (X.atom j).book.card := by
  calc (Lset X i j).card ≤ ((X.atom j).book.image fun x => (Weak.frame X i).p - x.val - 1).card := by
        apply card_le_card
        intro l hl
        simp only [Lset, mem_filter] at hl
        obtain ⟨x, hx, hxl⟩ := hl.2
        exact mem_image.mpr ⟨x, hx, by omega⟩
    _ ≤ _ := card_image_le

theorem card_Rset_le (X : State L) (i : X.ord.idx) (j : X.aIdx) :
    (Rset X i j).card ≤ (X.atom j).book.card := by
  calc (Rset X i j).card ≤ ((X.atom j).book.image fun x => x.val - (Weak.frame X i).q - 1).card := by
        apply card_le_card
        intro l hl
        simp only [Rset, mem_filter] at hl
        obtain ⟨x, hx, hxl⟩ := hl.2
        exact mem_image.mpr ⟨x, hx, by omega⟩
    _ ≤ _ := card_image_le

/-- the geometric conditions on an admissible index. -/
def ShellOK (X : State L) (i : X.ord.idx) : ShellIx X.aIdx → Prop
  | .base => True
  | .oneL l j => l ∈ Lset X i j
  | .oneR r j => r ∈ Rset X i j
  | .mixD l r j => l ∈ Lset X i j ∧ r ∈ Rset X i j
  | .mixBC l r j k => r ∈ Rset X i j ∧ l ∈ Lset X i k
  | .mixBE l r j k => r ∈ Rset X i j ∧ l ∈ Lset X i k

theorem shellOK_of_mem {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx}
    (ht : t ∈ Weak.shells X i) : ShellOK X i t := by
  unfold Weak.shells ShellIx.admissible at ht
  simp only [mem_union, mem_image, mem_filter, mem_product, mem_singleton] at ht
  rcases ht with (((((h | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
    ⟨x, hx, rfl⟩)
  · subst h; trivial
  · exact mem_filter.mpr ⟨hx.1.1, hx.2⟩
  · exact mem_filter.mpr ⟨hx.1.1, hx.2⟩
  · exact ⟨mem_filter.mpr ⟨hx.1.1, hx.2.1⟩, mem_filter.mpr ⟨hx.1.2.1, hx.2.2⟩⟩
  · exact ⟨mem_filter.mpr ⟨hx.1.2.1, hx.2.1⟩, mem_filter.mpr ⟨hx.1.1, hx.2.2⟩⟩
  · exact ⟨mem_filter.mpr ⟨hx.1.2.1, hx.2.1⟩, mem_filter.mpr ⟨hx.1.1, hx.2.2⟩⟩

theorem pos_facts {X : State L} (hX : WellFormed P ω o X) {i : X.ord.idx} {j : X.aIdx}
    (hj : j ∈ Weak.conn X i) :
    ∃ p, (X.atom j).grade = p ∧ 1 ≤ p ∧ (X.atom j).book.card ≤ P.s * p := by
  simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hj
  obtain ⟨p, x, α, I0, hk⟩ := hj.1
  exact ⟨p, by simp only [Atom.grade, hk], (hX.j0.pos j p x α I0 hk).1, hX.j3.pos j p x α I0 hk⟩

section T2
variable {X : State L} (hP : P.Valid) (hX : WellFormed P ω o X) {i : X.ord.idx}
  (hi : i ∈ Weak.short P X)
include hP hX hi

theorem T2c {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    X.part.IsBooking (Weak.tBook X i t) ∧ (Weak.tBook X i t).card ≤ P.s * Weak.tGrade P X i t :=
  book_union P ω o hX i (Weak.reset P X i) (Weak.card_book_le_reset P X i (hX.j3.ord i)) t.conns
    fun _ hj => conns_mem ht hj

theorem T2b_supp {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t)) (Weak.A P X i t) := by
  have hbk := (hX.j2.ord i).2.2
  have hPb : (Weak.frame X i).P = (X.ord.entry i).book := X.pvFrame_P hbk
  have hW : PV.Local (Weak.frame X i).P (Transfer.lift X.part (Weak.goff X i)) := by
    rw [hPb]; exact Transfer.lift_local _ (goff_supp P ω o hX i)
  have hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book := by
    intro j hj
    have hjc := conns_mem ht hj
    simp only [Weak.conn, PV.Frame.conn, mem_filter, mem_univ, true_and] at hjc
    obtain ⟨p, x, α, I0, hk⟩ := hjc.1
    exact (hX.j2.pos j p x α I0 hk).2.2.1.2
  exact antisym_supp (Transfer.pull_supported _ (shell_local P i t hPb hW hc))

theorem T2e (cs : List X.aIdx) :
    (((Weak.shells X i).filter fun t => t.conns = cs).card : ℝ) ≤
      P.Ke * ((X.ord.entry i).grade + (cs.map fun j => (X.atom j).grade).sum + 1) ^ 2 := by
  have hnat : ((Weak.shells X i).filter fun t => t.conns = cs).card ≤
      3 * P.s ^ 2 * ((X.ord.entry i).grade + (cs.map fun j => (X.atom j).grade).sum + 1) ^ 2 := by
    have hs1 : 1 ≤ P.s := le_trans (by decide : 1 ≤ 3) hP.three_le_s
    set g := (X.ord.entry i).grade
    rcases (Weak.shells X i).filter (fun t => t.conns = cs) |>.eq_empty_or_nonempty with h | ⟨t0, ht0⟩
    · rw [h, card_empty]; exact Nat.zero_le _
    have hmem : ∀ t ∈ (Weak.shells X i).filter (fun t => t.conns = cs),
        t ∈ Weak.shells X i ∧ t.conns = cs := fun t ht => mem_filter.mp ht
    have hcon : ∀ j ∈ cs, j ∈ Weak.conn X i := by
      obtain ⟨h1, h2⟩ := hmem t0 ht0
      exact fun j hj => conns_mem h1 (h2 ▸ hj)
    rcases cs with _ | ⟨j, _ | ⟨k, _ | ⟨m, cs⟩⟩⟩
    · have hsub : (Weak.shells X i).filter (fun t => t.conns = []) ⊆ {ShellIx.base} := by
        intro t ht
        have h2 := (hmem t ht).2
        cases t with
        | base => exact mem_singleton_self _
        | oneL _ _ | oneR _ _ | mixD _ _ _ | mixBC _ _ _ _ | mixBE _ _ _ _ => cases h2
      have h1 : ((Weak.shells X i).filter (fun t => t.conns = [])).card ≤ 1 := by
        simpa only [card_singleton] using card_le_card hsub
      have hs2 : 1 ≤ P.s ^ 2 := one_le_pow₀ hs1
      have hg2 : 1 ≤ (g + ([].map fun j => (X.atom j).grade).sum + 1) ^ 2 :=
        one_le_pow₀ (Nat.succ_le_succ (Nat.zero_le _))
      exact h1.trans (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 1 ≤ 3) hs2) hg2)
    · obtain ⟨pj, hgr, hp1, hb⟩ := pos_facts P ω o hX (hcon j List.mem_cons_self)
      have hsub : (Weak.shells X i).filter (fun t => t.conns = [j]) ⊆
          (((Lset X i j).image fun l => ShellIx.oneL l j) ∪ ((Rset X i j).image fun r => ShellIx.oneR r j)) ∪
          ((Lset X i j ×ˢ Rset X i j).image fun x => ShellIx.mixD x.1 x.2 j) := by
        intro t ht
        obtain ⟨h1, h2⟩ := hmem t ht
        have h3 := shellOK_of_mem h1
        cases t with
        | base | mixBC _ _ _ _ | mixBE _ _ _ _ => cases h2
        | oneL l j' =>
          cases h2
          exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨l, h3, rfl⟩))
        | oneR r j' =>
          cases h2
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨r, h3, rfl⟩))
        | mixD l r j' =>
          cases h2
          exact mem_union_right _ (mem_image.mpr ⟨(l, r), mem_product.mpr h3, rfl⟩)
      have hc2 : ((Weak.shells X i).filter (fun t => t.conns = [j])).card ≤
          (Lset X i j).card + (Rset X i j).card + (Lset X i j).card * (Rset X i j).card := by
        refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
        refine add_le_add ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
          (card_image_le.trans (by rw [card_product]))
      have ha := (card_Lset_le X i j).trans hb
      have hb' := (card_Rset_le X i j).trans hb
      have hc3 : ((Weak.shells X i).filter (fun t => t.conns = [j])).card ≤
          P.s * pj + P.s * pj + (P.s * pj) * (P.s * pj) :=
        hc2.trans (add_le_add (add_le_add ha hb') (Nat.mul_le_mul ha hb'))
      have hm : P.s * pj ≤ (P.s * pj) * (P.s * pj) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hp1)
      have hc4 : P.s * pj + P.s * pj + (P.s * pj) * (P.s * pj) ≤ 3 * ((P.s * pj) ^ 2) := by
        rw [sq]; omega
      have hsq : (P.s * pj) ^ 2 ≤ P.s ^ 2 * (g + pj + 1) ^ 2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hgr, add_zero]
      exact (hc3.trans hc4).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hsq)
    · obtain ⟨pj, hgj, hpj, hbj⟩ := pos_facts P ω o hX (hcon j List.mem_cons_self)
      obtain ⟨pk, hgk, hpk, hbk⟩ := pos_facts P ω o hX (hcon k (List.mem_cons_of_mem _ List.mem_cons_self))
      have hsub : (Weak.shells X i).filter (fun t => t.conns = [j, k]) ⊆
          ((Lset X i k ×ˢ Rset X i j).image fun x => ShellIx.mixBC x.1 x.2 j k) ∪
          ((Lset X i k ×ˢ Rset X i j).image fun x => ShellIx.mixBE x.1 x.2 j k) := by
        intro t ht
        obtain ⟨h1, h2⟩ := hmem t ht
        have h3 := shellOK_of_mem h1
        cases t with
        | base | oneL _ _ | oneR _ _ | mixD _ _ _ => cases h2
        | mixBC l r j' k' =>
          cases h2
          exact mem_union_left _ (mem_image.mpr ⟨(l, r), mem_product.mpr ⟨h3.2, h3.1⟩, rfl⟩)
        | mixBE l r j' k' =>
          cases h2
          exact mem_union_right _ (mem_image.mpr ⟨(l, r), mem_product.mpr ⟨h3.2, h3.1⟩, rfl⟩)
      have hc2 : ((Weak.shells X i).filter (fun t => t.conns = [j, k])).card ≤
          (Lset X i k).card * (Rset X i j).card + (Lset X i k).card * (Rset X i j).card := by
        refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
        refine add_le_add (card_image_le.trans (by rw [card_product]))
          (card_image_le.trans (by rw [card_product]))
      have ha := (card_Lset_le X i k).trans hbk
      have hb' := (card_Rset_le X i j).trans hbj
      have hmul : (P.s * pk) * (P.s * pj) = P.s ^ 2 * (pk * pj) := by
        rw [sq, Nat.mul_mul_mul_comm]
      have hsq : pk * pj ≤ (g + (pj + pk) + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hgj, hgk, add_zero]
      have hc3 : ((Weak.shells X i).filter (fun t => t.conns = [j, k])).card ≤
          2 * (P.s ^ 2 * (pk * pj)) := by
        have hprod := Nat.mul_le_mul ha hb'
        rw [hmul] at hprod
        omega
      refine hc3.trans ?_
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)) hsq
    · exfalso
      obtain ⟨-, h2⟩ := hmem t0 ht0
      cases t0 <;> cases h2
  unfold Params.Ke
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    (Nat.cast_le (α := ℝ)).mpr hnat

end T2

end ShellB

end PX
