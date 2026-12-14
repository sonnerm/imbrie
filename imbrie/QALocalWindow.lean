import imbrie.QASelectedSplit

/-! # The terminal interval covers every atom that can change the measured energy difference -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open ImbrieModel PX.RP

namespace QAProtected.Local
variable {Crec : QRPC.ConstRec} {P : DisorderLaw} {γ : ℝ}
  {L : ℕ} {e : CD.Key} {n : ℕ} {r : QPRLK.RowKey''} {k : ℕ} {x : QPT1Price.coords e → ℝ}
local notation "F₀" => QXFinal3.F3g Crec P QUConst.qStar
local notation "p₀" => QUConst.qStar.par1
local notation "J₀" => QPT1Price.jOf (QPRun.RuleFam.par F₀) e
local notation "H₀" => QUGCbStmt.chg (L := L) (Prod.fst r)
local notation "D₀" => QCDom.DStar F₀ p₀ γ L e n r
local notation "K₀" => QUFinP.KBg Crec P QUConst.qStar 833 0 L e J₀
local notation "Km₀" => QUFinP.KmBg Crec P QUConst.qStar 833 0 L e J₀

def windows (Crec : QRPC.ConstRec) (P : DisorderLaw) (L : ℕ) (e : CD.Key) (j : ℕ) :
    Finset (Fin L) :=
  let N := QPT1Price.jOf (QXFinal3.F3g Crec P QUConst.qStar).par e
  if j = N then (if N = 0 then Finset.univ else QUFinP.KBg Crec P QUConst.qStar 833 0 L e N j)
  else QUFinP.KmBg Crec P QUConst.qStar 833 0 L e N j

local notation "V₀" => windows Crec P L e

theorem window_step (hj : k < J₀) : V₀ k = Km₀ k := by
  simp only [windows]
  rw [QUNear.ite_neg' hj.ne]

theorem nested (hj : k < J₀) : V₀ (k+1) ⊆ V₀ k := by
  rw [window_step hj]
  have h : K₀ (k+1) ⊆ Km₀ k := QULk.KT_succ_sub_KmT _ _ _ _ _ _ _ k
  simp only [windows]
  split
  · rw [QUNear.ite_neg' (Nat.ne_zero_of_lt hj)]
    exact h
  · exact (QULk.KmT_sub_KT _ _ _ _ _ _ _ (k+1)).trans h

theorem changed_book (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty)
    (hx : x ∈ D₀) :
    ∃ i, QPRLT1.IsPrin F₀ γ (QPRLT1.ofBox e x) e n (QPRLT1.runL F₀ p₀ γ L e r.1 x J₀).Y.st
      (QPRLT1.runL F₀ p₀ γ L e r.1 x J₀).F i ∧
      H₀ ⊆ (QPRLT1.runL F₀ p₀ γ L e r.1 x J₀).Y.st.part.phys
        ((QPRLT1.runL F₀ p₀ γ L e r.1 x J₀).Y.st.ord.entry i).book := by
  obtain ⟨i,hi⟩ := hx.1.2
  refine ⟨i,hi.1,?_⟩
  intro z hz
  have hyB : ((z : ℕ) : ℤ) ∈ r.2 := QUT1Ref.labDiff_sub_book
    (hr.mono (QPD4.rowBaseC_sub _ _ _ _ _ _ _)) z (Finset.mem_filter.mp hz).2
  rw [← hi.2] at hyB
  obtain ⟨z', hz', heq⟩ := Finset.mem_image.mp hyB
  rwa [QPRLK.cast_inj L heq] at hz'

theorem room (γ : ℝ) :
    QULk.dK 0 (QULd.pF 833) (QUGSep.gk (F₀).par) QULq.gdB J₀ + QULk.DpT 833 40 J₀ ≤
      reach (F₀).bp ((F₀).P γ) (J₀ + 1) + 1 + 12 * ((F₀).P γ).a (J₀ + 1) :=
  QULq.hN_F3B P.densityBound (QPConstEx.epsOf γ) (by decide) (by decide) J₀

theorem contained (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀)
    (hj : k < J₀) : H₀ ⊆ V₀ k := by
  have hm : ∀ j, k ≤ j → j ≤ J₀ → V₀ j ⊆ V₀ k := by
    intro j h
    induction j, h using Nat.le_induction with
    | base => exact fun _ => Finset.Subset.refl _
    | succ j _ ih => exact fun h => (nested h).trans (ih (Nat.le_of_succ_le h))
  refine Finset.Subset.trans ?_ (hm J₀ hj.le le_rfl)
  simp only [windows]
  rw [QUNear.ite_pos' True.intro, QUNear.ite_neg' (Nat.ne_zero_of_lt hj)]
  obtain ⟨i,hi,hb⟩ := changed_book hr hx
  intro z hz
  exact QULd.prin_book_inner hi ((Nat.le_add_right _ _).trans (room (Crec := Crec) (P := P) (e := e) γ)) (hb hz)

theorem last [QRPC.Adm Crec] (hγ : (F₀).InRange γ)
    (hr : (QPD4.rowBaseC'' F₀ p₀ γ L e n r).Nonempty) (hx : x ∈ D₀)
    (a : (QPRLT1.runL F₀ p₀ γ L e r.1 x J₀).Y.st.aIdx)
    (ha : (I1RLDefs.aSupp (QPRLT1.runL F₀ p₀ γ L e r.1 x J₀).Y a ∩ H₀).Nonempty) :
    I1RLDefs.aSupp (QPRLT1.runL F₀ p₀ γ L e r.1 x J₀).Y a ⊆ V₀ J₀ := by
  simp only [windows]
  rw [QUNear.ite_pos' True.intro]
  split
  · exact Finset.subset_univ _
  · rename_i hj
    obtain ⟨i,hi,hb⟩ := changed_book hr hx
    obtain ⟨z,hz⟩ := ha
    obtain ⟨hz1,hz2⟩ := Finset.mem_inter.mp hz
    obtain ⟨hl,hu⟩ := QPKeys.ivOf_mem (hb hz2)
    intro w hw
    have hd := row_diam hγ hr x J₀
    have h1 := hd a z hz1 w hw
    have h2 := hd a w hw z hz1
    have hd' : 617 * QPConstEx.aT (J₀ + 1) ≤ QULk.DpT 833 40 J₀ := by
      generalize J₀ = j at *
      cases j with
      | zero => contradiction
      | succ j => exact Nat.mul_le_mul_right _ (by decide : 617 ≤ 833)
    unfold QPRLT1.runL at hl hu
    exact QULd.prin_inner (y := w) (m := QULk.DpT 833 40 J₀) hi
      (room (Crec := Crec) (P := P) (e := e) γ) (by omega) (by omega)

end QAProtected.Local
