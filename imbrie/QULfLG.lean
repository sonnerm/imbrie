import imbrie.QULfSplit
import imbrie.QULocShell
import imbrie.QULocPass
import imbrie.FCRun

/-! # QULfLG · `QPLR.PassC.lg` without T5's global split agreement (worker QULf; log `QU_LF_log.md` §1)

`QULocShell.lg_wf` / `lg_recClos` and `QULocPass.lg_local` read the global `SplitAgree` only to rewrite
the corrected split as `smear` everywhere. The pass compares the primitives at the records booked
inside `Km` only (`QULocPass.locEq_cpassC`). Here:

* `LocSplit par x Km`: at every record booked inside `Km`, `splitT (op) = pinch (op)`;
* **`lg_localS`**, **`lg_recClosS`**: `PassC.lg` from `LocSplit`, disjoint cores, and gate one at the cores
  meeting the closure of each record booked inside `Km` (`recClos`, `Book`, record supports);
* **`lg_dt`**: `PassC.lg` at a state from DT's frame invariants (`DT.FrameRes`, through
  `QULfSplit.splitT_local`), (F-a), `TabLoc`, guards inside cells, `B ⊆ S`, disjoint cores, `Book`, the
  records booked inside `Km` supported on their bookings, and gate one at every core meeting `recClos`
  of such a record. No global split agreement, no hypothesis at cores away from `Km`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULfLG

open MBL PX

variable {L : ℕ}

/-- **The local split hypothesis at a state**: the corrected split of the operator of every record
booked inside `Km` is its pinching (the rule's split). -/
def LocSplit (par : I1FRun.Params) (x : I1WRun.WSt L) (Km : Finset (Fin L)) : Prop :=
  ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
    I1WTRun.splitT par x.Y.st x.F x.gt (x.Y.st.ord.entry i).op = PX.pinch (x.Y.st.ord.entry i).op

section LemG
variable (par : I1FRun.Params) (W : I1WRun.WPar) (x : I1WRun.WSt L)

/-- **Local Lemma G with the local split hypothesis** (`QPLR.PassC.lg`): `LocSplit`, disjoint cores,
and for each record booked inside `Km` a set `S i` through which its accepted shells read the plus
label, every core meeting `S i` of gate one. -/
theorem lg_localS (Km : Finset (Fin L)) (hsp : LocSplit par x Km)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (S : x.Y.st.ord.idx → Finset (Fin L))
    (hg : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ S i).Nonempty → c.2 = 1)
    (hA : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      ∀ t ∈ Weak.acc W.P x.Y.st i, ∀ y ∉ S i, ∀ z,
        Weak.A W.P { x.Y.st with plus := QURLSmear.flipAt y z } i t =
          Weak.A W.P { x.Y.st with plus := z } i t) :
    QLRun.LocEq Km (PX.FC.wPassC par W x) (I1JPass.gpassF W.P x.Y) := by
  have e2 : I1JPass.gpassF W.P x.Y =
      PX.FC.cpassC W.P x.Y (I1WPass.rulePrim W.P x.Y.st) (I1JPass.IsLongF W.P x.Y.st) := by
    rw [PX.FC.cpassC_rulePrim]
    rfl
  unfold PX.FC.wPassC
  rw [e2]
  refine QULocPass.locEq_cpassC W.P x.Y _ _ _ Km fun i hi => ⟨?_, fun t ht => ?_⟩
  · show I1WTRun.splitT par x.Y.st x.F x.gt (x.Y.st.ord.entry i).op = PX.pinch (x.Y.st.ord.entry i).op
    exact hsp i hi
  · show I1WPrim.shellS W.P (I1WPrim.coreUnits x.F x.gt) x.Y.st i t = Weak.A W.P x.Y.st i t
    exact QURLSmear.shellS_local W.P (S i) _ hd (hg i hi) x.Y.st i t (hA i hi t ht)

/-- **Local Lemma G at the closures**: `LocSplit`, disjoint cores, `Book`, the records booked inside
`Km` supported on their bookings, gate one at every core meeting `recClos` of such a record. -/
theorem lg_recClosS (Km : Finset (Fin L)) (hsp : LocSplit par x Km)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hb : I1RPShell.Book x.Y)
    (hsup : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book) (x.Y.st.ord.entry i).op)
    (hg : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ QULocShell.recClos x.Y i).Nonempty → c.2 = 1) :
    QLRun.LocEq Km (PX.FC.wPassC par W x) (I1JPass.gpassF W.P x.Y) :=
  lg_localS par W x Km hsp hd (QULocShell.recClos x.Y) hg
    (fun i hi t ht y hy z => QULocShell.hA_recClos W.P x.Y hb i (hsup i hi) t ht y hy z)

/-- **`LocSplit` from DT's frame invariants** (`QULfSplit.splitT_local`) and gate one at the cores
meeting the closure of every record booked inside `Km`. -/
theorem locSplit_dt (Km : Finset (Fin L))
    (hres : DT.FrameRes (x.Y.st.S : Op L) (I1TCover.coreList x.Y.st x.F x.gt) (DT.eT x.Y.st x.F))
    (hA : I1VFrame.FA x.Y.st) (hTL : DT.TabLoc x.Y.st x.F)
    (hgc : ∀ Pc ∈ x.F.cores, (RS.clip L Pc.iv).Nonempty → ∃ c, RS.clip L Pc.guard ⊆ x.Y.st.part.cell c)
    (hK3 : ∀ Pc ∈ x.F.cores, Pc.iv.Sub Pc.guard)
    (hsup : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book) (x.Y.st.ord.entry i).op)
    (hg : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ QULocShell.recClos x.Y i).Nonempty → c.2 = 1) :
    LocSplit par x Km := fun i hi =>
  QULfSplit.splitT_local par hres hA hTL hgc hK3 (x.Y.st.ord.entry i).book (hsup i hi)
    fun c hc hne => hg i hi c hc (hne.mono
      (Finset.inter_subset_inter (Finset.Subset.refl _) (QULocShell.book_sub_recClos x.Y i)))

/-- **`QPLR.PassC.lg` at a state, without the global split agreement**: DT's frame invariants
(`FrameRes`), (F-a), `TabLoc`, every core's guard inside a cell and `B ⊆ S`, pairwise disjoint cores,
`Book`, the records booked inside `Km` supported on their bookings, and gate one at every core meeting
the closure `recClos` of such a record. Cores of gate below one away from those closures are allowed. -/
theorem lg_dt (Km : Finset (Fin L))
    (hres : DT.FrameRes (x.Y.st.S : Op L) (I1TCover.coreList x.Y.st x.F x.gt) (DT.eT x.Y.st x.F))
    (hA : I1VFrame.FA x.Y.st) (hTL : DT.TabLoc x.Y.st x.F)
    (hgc : ∀ Pc ∈ x.F.cores, (RS.clip L Pc.iv).Nonempty → ∃ c, RS.clip L Pc.guard ⊆ x.Y.st.part.cell c)
    (hK3 : ∀ Pc ∈ x.F.cores, Pc.iv.Sub Pc.guard)
    (hd : (I1WPrim.coreUnits (L := L) x.F x.gt).Pairwise (fun c c' => Disjoint c.1 c'.1))
    (hb : I1RPShell.Book x.Y)
    (hsup : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry i).book) (x.Y.st.ord.entry i).op)
    (hg : ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ Km →
      ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, (c.1 ∩ QULocShell.recClos x.Y i).Nonempty → c.2 = 1) :
    QLRun.LocEq Km (PX.FC.wPassC par W x) (I1JPass.gpassF W.P x.Y) :=
  lg_recClosS par W x Km (locSplit_dt par x Km hres hA hTL hgc hK3 hsup hg) hd hb hsup hg

end LemG

end QULfLG
