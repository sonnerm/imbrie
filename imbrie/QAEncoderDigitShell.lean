import imbrie.QAEncoderDigitLayout

/-! A shell has at most two connectors. The ordinary seed inherits
the slot cursor, while both connector anchors see the shell cursor.
These are all the factors that can use its diameter allowance. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace QAEncoder.Digits
variable {L m : ℕ} (U : Finset ℤ) (g : QPBXEncF.Gd)

def connectorFee (a : QPBXTC.CLEx L) (pos : List ℕ) (c : ℤ) : ℕ :=
  hop g pos (start a c) ∅ a.toL + bill U g a.toL pos (start a c)

theorem carrier_bill (σ : QPBXT.SInfo L) (cc κ S z z') (a : QPBXTC.CLEx L) (nums : Fin m → QPBXTC.NumD L)
    (y y' as) (hn : (QPBXT.img S).Nonempty) (pos : List ℕ) (c : ℤ) :
    bill U g (QPBXTC.CLEx.shell σ cc κ S z z' a m nums (fun _ => ∅) y y' as).toL pos c =
      bill U g a.toL (pos ++ [0,0]) ((QPBXT.img S).min' hn) +
      ∑ i, connectorFee U g (as i) (pos ++ [i.val+1]) c := by
  simp [QPBXTC.CLEx.toL,bill,QPBXEncFInj.ancW,QPBXBitsGeo.img_empty,QPCodex.ShellAddress.entry,hn,connectorFee,start]

theorem connectors {H : Finset ℤ} {c : ℤ} (as : Fin m → QPBXTC.CLEx L)
    (hk : ∀ i, Layout U g (as i)) (hm : m ≤ 2) (pos : List ℕ)
    (hl : ∀ i, QR3P.loc U (as i).toL ⊆ H) (hc : c ∈ H) :
    (∑ i, connectorFee U g (as i) (pos ++ [i.val+1]) c) ≤
      9 * (∑ i, digits U (as i)) + 4 * size H := by
  apply le_trans (b := ∑ i, (9 * digits U (as i) + 2 * size H))
  · refine sum_le_sum fun i _ => ?_
    have h₀ := Layout.canonical U g (hk i) (pos ++ [i.val+1]) (hl i) hc
    have h₁ := hop_bound U g (pos ++ [i.val+1]) (hl i) (start_mem (hl i) hc)
    rw [connectorFee]
    omega
  · rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have := Nat.mul_le_mul_right (2 * size H) hm
    omega

theorem layout_shell (σ : QPBXT.SInfo L) (cc κ S z z') (a : QPBXTC.CLEx L) (nums : Fin m → QPBXTC.NumD L)
    (y y' as) (hn : (QPBXT.img S).Nonempty) (hm : m ≤ 2) (ha : Layout U g a)
    (hk : ∀ i, Layout U g (as i)) :
    Layout U g (.shell σ cc κ S z z' a m nums (fun _ => ∅) y y' as) := by
  intro pos H c hl hc
  let sh := QPBXTC.CLEx.shell σ cc κ S z z' a m nums (fun _ => ∅) y y' as
  let D := QR3P.loc U sh.toL
  have hD : QPBXT.img S ∪ QR3P.loc U a.toL ⊆ D := subset_union_right.trans subset_union_left
  have hsk (i : Fin m) : QR3P.loc U (as i).toL ⊆ D :=
    subset_union_right.trans ((subset_biUnion_of_mem
      (fun j => QPBXT.img (∅ : Finset (Fin L)) ∪ QR3P.loc U (as j).toL) (mem_univ i)).trans subset_union_right)
  have hmin : (QPBXT.img S).min' hn ∈ D := hD (mem_union_left _ (min'_mem _ _))
  have h₀ := (Layout.bound U g ha (pos ++ [0,0]) (subset_union_right.trans hD) hmin).trans
    (Nat.add_le_add le_rfl (extra_le _ _ _))
  have he : Thread.Colleague sh := True.intro
  rw [ite_eq_left he, carrier_bill _ _ _ _ _ _ _ _ _ _ _ _ _ hn, digits]
  change size D + (_ + _) ≤ 9 * (size D + _ + _) + extra sh H c
  rw [extra,ite_eq_left he]
  split
  · rename_i hx
    have hh := shell_start σ cc κ S z z' a nums (fun _ => ∅) y y' as hn c
    have hy : c = (QPBXT.img S).min' hn := hx.symm.trans hh
    have h₁ := connectors U g as hk hm pos hsk (show c ∈ D by rw [hy]; exact hmin)
    omega
  · have h₁ := connectors U g as hk hm pos (fun i => (hsk i).trans hl) hc
    omega

variable {F : QPRun.RuleFam} {γ : ℝ} {ω : ImbrieModel.Disorder}

theorem layout (site : Fin L) : ∀ a : QPBXTC.CLEx L, Thread.Slots a →
    QPBXTCStruct.CLT (QPBXTCStruct.RunSh F γ ω L) a → Layout U g a
  | .opq e, _, _ => opaque_layout U g e
  | .un k S z z' a, hs, h => by
    obtain ⟨rfl,hs⟩ := hs
    exact unary U g k z z' (layout site a hs h.2)
  | .word cc S₀ z₀ z₀' a m S z z' as, hs, h => by
    obtain ⟨rfl,hs,hk⟩ := hs
    have he : S = fun _ => ∅ := funext fun i => (hk i).1
    rw [he]
    exact layout_word U g site cc z₀ z₀' z z' as (layout site a hs h.1)
      (fun i => layout site (as i) (hk i).2.2 (h.2 i)) h.2 (fun i => (hk i).2.1)
  | .shell σ cc κ S₀ z₀ z₀' a m nums S z z' as, hs, h => by
    obtain ⟨hn,hm⟩ := shell_slot site h
    have he : S = fun _ => ∅ := funext fun i => (hs.2.2 i).1
    rw [he]
    exact layout_shell U g σ cc κ S₀ z₀ z₀' a nums z z' as hn hm (layout site a hs.2.1 h.2.1)
      (fun i => layout site (as i) (hs.2.2 i).2.2 (h.2.2 i))

end QAEncoder.Digits
