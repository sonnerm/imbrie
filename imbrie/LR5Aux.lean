import imbrie.FHTier1Aux
import imbrie.I1RLReg

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace PX.LR

open PX PX.FH

variable {L : ℕ}

/-- A chain of boundaries inside stored (pairwise non-meeting) cells lies in one cell. -/
theorem chain_cell (cs : List PP.Iv) (hcd : cs.Pairwise fun c c' => ¬ c.Meets c') (a b : ℤ) (hab : a < b)
    (cover : ∀ i : ℤ, a < i → i ≤ b → ∃ d ∈ cs, d.lo < i ∧ i ≤ d.hi) :
    ∃ d ∈ cs, d.lo ≤ a ∧ b ≤ d.hi := by
  obtain ⟨d0, hd0, hl0, hh0⟩ := cover (a + 1) (by omega) (by omega)
  refine ⟨d0, hd0, by omega, ?_⟩
  have : ∀ k : ℕ, a + 1 + k ≤ b → a + 1 + k ≤ d0.hi := by
    intro k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      obtain ⟨d', hd', hl', hh'⟩ := cover (a + 1 + (k + 1 : ℕ)) (by push_cast; omega) (by push_cast at hk ⊢; omega)
      by_cases he : d0 = d'
      · subst he; push_cast at hh' ⊢; omega
      · exfalso
        have : Std.Symm (fun c c' : PP.Iv => ¬ c.Meets c') := ⟨fun c c' h hm => h ⟨hm.2, hm.1⟩⟩
        have := (List.Pairwise.forall hcd) hd0 hd' he
        exact this ⟨by push_cast at hl' hh' ⊢; omega, by push_cast at hl' hh' ⊢; omega⟩
  have h := this (b - a - 1).toNat (by omega)
  omega

theorem cellCard_aux {F : FPar} {guard : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : Adm F guard hard CC.empty H) (hmono : Monotone F.a)
    (hsep : ∀ k, 2 * F.gl (F.a k) ≤ F.sep (F.a k)) (hgl : Monotone F.gl) (j : ℕ)
    (c : Fin (oPart (L := L) (fRegFrom F.a CC.empty H j)).n) :
    ((oPart (L := L) (fRegFrom F.a CC.empty H j)).cell c).card ≤ max 1 (F.gl (F.a j)) := by
  have hfar : ∀ r ∈ H, ∀ P ∈ (fRegFrom F.a CC.empty H r.k).cores,
      P.iv.Sub r.B ∨ F.sep P.tag < r.B.gap P.iv :=
    fun r hr P hP => closLoop_far _ _ _ _ _ (hA.recs r hr).clos P hP
  have hI := adm_inv_before F hmono hsep guard hard H hA hfar j
  have hreg : fRegFrom F.a CC.empty H j = fReg F.a H j := rfl
  set cs := (fRegFrom F.a CC.empty H j).cells with hcs
  -- the length of a stored cell
  have hlen : ∀ d ∈ cs, d.len ≤ F.gl (F.a j) := by
    intro d hd
    obtain ⟨P, hP, hg, -⟩ := hI.k2g d hd
    obtain ⟨r, hr, ht⟩ := hI.tag P hP
    have hrj : r.k < j := by simpa [Hist.before] using (List.mem_filter.1 hr).2
    have h3 := (hI.k3 P hP).2
    rw [hg, ht] at h3
    exact h3.trans (hgl (hmono hrj.le))
  -- two sites of one cell
  have key : ∀ a b : Fin L, a ∈ (oPart (L := L) (fRegFrom F.a CC.empty H j)).cell c →
      b ∈ (oPart (L := L) (fRegFrom F.a CC.empty H j)).cell c → a ≤ b →
      b.val + 1 ≤ a.val + max 1 (F.gl (F.a j)) := by
    intro a b ha hb hab
    have hab' : a.val ≤ b.val := hab
    rcases hab'.eq_or_lt with he | hlt
    · have := le_max_left 1 (F.gl (F.a j)); omega
    · have hsame : (oPart (L := L) (fRegFrom F.a CC.empty H j)).cellOf a =
          (oPart (L := L) (fRegFrom F.a CC.empty H j)).cellOf b := by
        rw [Partition.cellOf_eq (P := _) ha, Partition.cellOf_eq (P := _) hb]
      have hs := (I1RLReg.partOf_same_iff cs hab').1 hsame
      have cover : ∀ i : ℤ, (a.val : ℤ) < i → i ≤ b.val → ∃ d ∈ cs, d.lo < i ∧ i ≤ d.hi := by
        intro i h1 h2
        by_contra hno
        have hin : i.toNat ∈ RS.cutSet L cs := by
          simp only [RS.cutSet, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, Or.inr (Or.inr ?_)⟩
          rintro ⟨d, hd, h3, h4⟩
          exact hno ⟨d, hd, by omega, by omega⟩
        exact hs _ hin ⟨by omega, by omega⟩
      obtain ⟨d, hd, hl, hh⟩ := chain_cell cs hI.cd (a.val : ℤ) b.val (by exact_mod_cast hlt) cover
      have := hlen d hd
      have hl2 : d.len = (d.hi - d.lo + 1).toNat := rfl
      have := le_max_right 1 (F.gl (F.a j))
      omega
  -- the cell is inside `Icc min max`
  by_cases hne : ((oPart (L := L) (fRegFrom F.a CC.empty H j)).cell c).Nonempty
  · set S := (oPart (L := L) (fRegFrom F.a CC.empty H j)).cell c
    have hsub : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun z hz =>
      Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩
    have h1 := Finset.card_le_card hsub
    rw [Fin.card_Icc] at h1
    have h2 := key _ _ (Finset.min'_mem _ hne) (Finset.max'_mem _ hne) (Finset.min'_le _ _ (Finset.max'_mem _ hne))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

end PX.LR
