import imbrie.FCStart

set_option autoImplicit false

noncomputable section

namespace PX.LR

open MBL ImbrieModel PX PX.FH
open Birth.Stage (Numerics)

variable {L : ℕ}

theorem partition_eq_single (Pt : Partition L) (hn : Pt.n = L) (hc : ∀ j : Fin (Pt.n + 1), Pt.cut j = j.val) :
    Pt = Partition.single L := by
  obtain ⟨n, cut, m, z, l⟩ := Pt
  simp only at hn hc
  subst hn
  have : cut = fun j => j.val := funext hc
  subst this
  rfl

theorem cutSet_nil (L : ℕ) : RS.cutSet L [] = Finset.range (L + 1) := by
  ext i
  simp [RS.cutSet]

theorem partOf_nil (L : ℕ) : RS.partOf L [] = Partition.single L := by
  have hs := cutSet_nil L
  have hn : (RS.partOf L []).n = L := by
    show (RS.cutSet L []).card - 1 = L
    rw [hs]; simp
  refine partition_eq_single _ hn fun j => ?_
  show (RS.cutSet L []).orderEmbOfFin (RS.cutSet_card L []) j = j.val
  have := Finset.orderEmbOfFin_unique (s := RS.cutSet L []) (RS.cutSet_card L [])
    (f := fun j : Fin ((RS.cutSet L []).card - 1 + 1) => j.val) (fun j => by
      have h3 : (RS.cutSet L []).card = L + 1 := by rw [hs]; simp
      have h4 : (j : ℕ) ∈ Finset.range (L + 1) := by
        simp only [Finset.mem_range]; have := j.2; omega
      rwa [← hs] at h4)
    (fun a b h => h)
  exact (congrFun this j).symm

theorem part_fstartY_aux (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (a : ℕ → ℕ) (H : FH.Hist) :
    (FC.fstartY P n μ ω o L plus).st.part = oPart (L := L) (fRegFrom a CC.empty H 0) := by
  have h : (fRegFrom a CC.empty H 0).cells = [] := by
    simp [fRegFrom, Hist.before, applyRecs, CC.empty]
  show Partition.single L = RS.partOf L _
  rw [h, partOf_nil]

end PX.LR
