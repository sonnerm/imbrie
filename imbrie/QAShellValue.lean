import imbrie.QAShellLocal
import imbrie.QULfVal
import imbrie.QUNvNF

/-! # Local variation under a common spin reset and reindexed bookings -/

set_option autoImplicit false
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL PX QUNv

namespace QAShell
variable {L : ℕ}

def pick (E : Partition L) (B K : Finset (Fin E.n)) (z : Config L) (l r : ℕ) (u : Config L) :=
  let H := Finset.univ.filter fun s : Fin E.n => PX.lo B ≤ s.val + l ∧ s.val ≤ PX.hi B + r
  Transfer.dec E (PV.splice K (PV.splice H (Transfer.enc E u) fun _ => z) fun _ => 0)

theorem pick_eq (E F : Partition L) (h : F = E) (B K : Finset (Fin E.n))
    (B' K' : Finset (Fin F.n)) (hb : F.phys B' = E.phys B) (hk : F.phys K' = E.phys K)
    (z : Config L) (l r : ℕ) (u : Config L) :
    pick F B' K' z l r u = pick E B K z l r u := by
  subst F
  rw [QULfVal.phys_inj E hb,QULfVal.phys_inj E hk]

theorem val_eq (X : State L) (i : X.ord.idx) (j : X.aIdx) (z : Config L)
    (l r : ℕ) (u : Config L) :
    let v := pick X.part (X.ord.entry i).book (X.atom j).book z l r u
    PZ.aVal {X with plus := z} i j l r u = ((X.atom j).op v v).re := rfl

variable {Y Z : PW.GState L} (e : I1RLDefs.LocIso (QUNear.UL L) Y Z)

theorem val_move (hp : Z.st.part = Y.st.part) (i : Y.st.ord.idx)
    (j : Y.st.aIdx) (z : Config L) (l r : ℕ) (u : Config L) :
    |PZ.aVal {Z.st with plus := z} (QUNear.eoU e i) (QUNear.eaU e j) l r u -
      PZ.aVal {Y.st with plus := z} i j l r u| ≤ ‖(Z.st.atom (QUNear.eaU e j)).op - (Y.st.atom j).op‖ := by
  have hj : Z.st.part.phys (Z.st.atom (QUNear.eaU e j)).book = Y.st.part.phys (Y.st.atom j).book :=
    e.ea_book ⟨j,Finset.subset_univ _⟩
  rw [val_eq,val_eq,pick_eq _ _ hp _ _ _ _ (eoU_book e i) hj, ← Complex.sub_re,
    ← Matrix.sub_apply]
  exact (Complex.abs_re_le_norm _).trans (PZ.entry_norm_le _ _ _)

theorem near_iff (i : Y.st.ord.idx) (j : Y.st.aIdx) :
    j ∈ near Y.st i ↔ QUNear.eaU e j ∈ near Z.st (QUNear.eoU e i) := by
  simp only [near,Finset.mem_filter,Finset.mem_univ,eoU_book,QUNear.eaU_apply,e.ea_book]

end QAShell
