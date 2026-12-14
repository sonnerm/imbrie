import imbrie.QASelectedHalo

/-! # The first state after the core splits into the stable region and two exterior intervals -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.PW

namespace QAProtected
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1

def leftSide (L : ℕ) (B : PP.Iv) (k : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun z => (z.val : ℤ) < B.lo - 500000 * (QPConstEx.aT (k+1) : ℤ)

def rightSide (L : ℕ) (B : PP.Iv) (k : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun z => B.hi + 500000 * (QPConstEx.aT (k+1) : ℤ) < (z.val : ℤ)

theorem split_side {S : Finset (Fin L)} {Z : GState L}
    (hd : QLPass.AllDiam (617 * QPConstEx.aT (k+1+1)) Z) {B : PP.Iv}
    (hs : ∀ z : Fin L, buffer B k z.val → z ∈ S) (j : Z.st.aIdx) :
    I1RLDefs.aSupp Z j ⊆ S ∨ I1RLDefs.aSupp Z j ⊆ leftSide L B k ∨ I1RLDefs.aSupp Z j ⊆ rightSide L B k := by
  by_cases h : I1RLDefs.aSupp Z j ⊆ S
  · exact Or.inl h
  obtain ⟨z,hz,hn⟩ := Finset.not_subset.mp h
  have hfar := mt (hs z) hn
  unfold buffer at hfar
  have hr := (QPConstEx.aT_ratio_nat (k+1)).2
  rcases not_and_or.mp hfar with l|r
  · refine Or.inr (Or.inl ?_)
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have := hd j z hz y hy
    omega
  · refine Or.inr (Or.inr ?_)
    intro y hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have := hd j y hy z hz
    omega

theorem row_diam (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (x : QPT1Price.coords e → ℝ) (j : ℕ) :
    QLPass.AllDiam (617 * QPConstEx.aT (j+1)) (QPRLT1.runL F₀ p₀ γ L e r.1 x j).Y := by
  obtain ⟨ω, l, hW, _, _⟩ := QFTyIDr.wit_of_rowBaseC hr
  have hL := QUDRFin.legal_F3g P QUConst.qStar hγ
  obtain ⟨g, hA⟩ := QPBX.adm_rHY hL hW.1 L l
  rw [QPRLT1.runL, QATests.decH_canonical hW rfl]
  exact QULt.allDiam_complCg (L := L) (Crec := Crec) P QUConst.qStar p₀ hL hA (QPT1Price.Qiv e) _ _ j

end QAProtected
