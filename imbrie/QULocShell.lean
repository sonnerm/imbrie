import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.I1RPCell
import imbrie.I1RPShell
import imbrie.QLShell
import imbrie.QURLSmear

/-! # QULocShell · (2b): the shells of a record read the plus label only through its closure

Round QA, worker QULoc (upstream LOCRUN's open item 2, the input `hA` of `QPLR.lg_of_wf`; log
`QU_LOC_log.md` §2).

The PV shell `A_t = Weak.A P X i t` of a record reads the plus label through the frame of the record
(`QLShell`: the kernel reads `Δ_j` of the connectors and `gap = Σ_j Δ_j`, and at an entry of `g^off` only
the atoms meeting the booking of the record contribute, `QLShell.gap_sub`). So it reads the plus label
only on the **closure** `recClos Y i`: the anchor and booking of the record and the support of every atom
whose booking meets its booking. Proved here through upstream's change-of-state theorem
`QLShell.A_eq`, applied to the two states that differ only by their plus label (`withPlus`, `plusIso`):

* `A_plus`: an admissible shell reads the plus label only on any `K` containing the record's anchor and
  booking and the support of every atom meeting the booking (`Book`, record supported on its booking);
* **`hA_recClos`**: the accepted shells of a record read the plus label only on its closure
  `recClos Y i`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL PX PX.PW

namespace QULocShell

open I1RLDefs I1RPShell I1RPCell I1QNat QLShell

variable {L : ℕ}

/-! ## 1. Two plus labels -/

/-- The state with its plus label replaced by `z`. -/
def withPlus (Y : GState L) (z : Config L) : GState L := ⟨{ Y.st with plus := z }, Y.geo, Y.orig⟩

/-- **Two plus labels that agree on `K` give the same names inside `K`** (nothing else differs). -/
def plusIso (Y : GState L) (z z' : Config L) (K : Finset (Fin L)) (h : ∀ i ∈ K, z' i = z i) :
    LocIso K (withPlus Y z) (withPlus Y z') where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := h
  ea := Equiv.refl _
  ea_kind := fun _ => rfl
  ea_book := fun _ => rfl
  eo := Equiv.refl _
  eo_grade := fun _ => rfl
  eo_anchor := fun _ => rfl
  eo_weight := fun _ => rfl
  eo_book := fun _ => rfl
  ep := Equiv.refl _
  ep_grade := fun _ => rfl
  ep_anchor := fun _ => rfl
  ep_weight := fun _ => rfl
  ep_book := fun _ => rfl
  ep_base := fun _ => rfl
  eg := Equiv.refl _
  eg_I := fun _ => rfl
  eg_n := fun _ => rfl
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

theorem plusVal (Y : GState L) (z z' : Config L) (K : Finset (Fin L)) (h : ∀ i ∈ K, z' i = z i) :
    I1RPVal.ValAgree (plusIso Y z z' K h) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## 2. The shells read the plus label only on the closure -/

/-- **The closure of a record**: its anchor and booking, and the support of every atom whose booking
meets its booking. -/
def recClos (Y : GState L) (i : Y.st.ord.idx) : Finset (Fin L) :=
  oSupp Y i ∪ (Finset.univ.filter fun j : Y.st.aIdx =>
    (Y.st.part.phys (Y.st.atom j).book ∩ Y.st.part.phys (Y.st.ord.entry i).book).Nonempty).biUnion
      (aSupp Y)

theorem oSupp_sub_recClos (Y : GState L) (i : Y.st.ord.idx) : oSupp Y i ⊆ recClos Y i :=
  Finset.subset_union_left

theorem book_sub_recClos (Y : GState L) (i : Y.st.ord.idx) :
    Y.st.part.phys (Y.st.ord.entry i).book ⊆ recClos Y i :=
  (Finset.subset_insert _ _).trans (oSupp_sub_recClos Y i)

theorem allClos_recClos (Y : GState L) (i : Y.st.ord.idx) :
    AllClos (Y.st.part.phys (Y.st.ord.entry i).book) (recClos Y i) Y := by
  intro j hj
  exact (Finset.subset_biUnion_of_mem (aSupp Y) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).trans
    Finset.subset_union_right

/-- **An admissible shell of a record reads the plus label only on `K`**, for every `K` containing the
record's anchor and booking and the support of every atom meeting its booking. -/
theorem A_plus (P : Params) (Y : GState L) (hb : Book Y) (g : Y.st.ord.idx) {K : Finset (Fin L)}
    (hg : oSupp Y g ⊆ K)
    (hsup : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry g).book) (Y.st.ord.entry g).op)
    (hcl : AllClos (Y.st.part.phys (Y.st.ord.entry g).book) K Y)
    (t : ShellIx Y.st.aIdx) (ht : t ∈ Weak.shells Y.st g) (z z' : Config L)
    (hz : ∀ i ∈ K, z' i = z i) :
    Weak.A P { Y.st with plus := z' } g t = Weak.A P { Y.st with plus := z } g t := by
  have hc : ∀ j ∈ t.conns, aSupp (withPlus Y z) j ⊆ K := by
    intro j hj
    have hcn := conn_of_admQ ((mem_shells_iff _ _ _).1 ht) j hj
    exact hcl j (conn_meets (hb.ord g) hcn).2
  have hut : smap Subtype.val (liftSh (fun j => aSupp (withPlus Y z) j ⊆ K) t hc) = t :=
    smap_liftSh _ t hc
  have hb1 : Book (withPlus Y z) := ⟨hb.ord, hb.anchor, hb.pos⟩
  have hb2 : Book (withPlus Y z') := ⟨hb.ord, hb.anchor, hb.pos⟩
  have h := A_eq (P := P) (P' := P) (plusIso Y z z' K hz) (plusVal Y z z' K hz) hb1 hb2 ⟨g, hg⟩ hsup hcl
    hcl rfl rfl (liftSh (fun j => aSupp (withPlus Y z) j ⊆ K) t hc)
    (by rw [hut]; exact (mem_shells_iff _ _ _).1 ht)
  have e2 : smap Subtype.val (smapEquiv (plusIso Y z z' K hz).ea
      (liftSh (fun j => aSupp (withPlus Y z) j ⊆ K) t hc)) = t := by
    show smap Subtype.val (smap (Equiv.refl _) (liftSh (fun j => aSupp (withPlus Y z) j ⊆ K) t hc)) = t
    rw [smap_smap]
    exact hut
  rw [e2, hut] at h
  exact h

/-- **(2b)**: the accepted shells of a record (`Book`, record supported on its booking) read the plus
label only on its closure `recClos Y i`. -/
theorem hA_recClos (P : Params) (Y : GState L) (hb : Book Y) (i : Y.st.ord.idx)
    (hsup : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry i).book) (Y.st.ord.entry i).op)
    (t : ShellIx Y.st.aIdx) (ht : t ∈ Weak.acc P Y.st i) (y : Fin L) (hy : y ∉ recClos Y i)
    (z : Config L) :
    Weak.A P { Y.st with plus := QURLSmear.flipAt y z } i t = Weak.A P { Y.st with plus := z } i t :=
  A_plus P Y hb i (oSupp_sub_recClos Y i) hsup (allClos_recClos Y i) t (Finset.mem_filter.1 ht).1 z
    (QURLSmear.flipAt y z) fun x hx => QURLSmear.flipAt_ne (fun (h : x = y) => hy (h ▸ hx)) z

end QULocShell
