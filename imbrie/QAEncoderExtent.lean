import imbrie.QAEncoderStamp
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun

/-! # Location of a principal's first visible rotation

A principal which contains any tracked site has an encompassing
rotation. Every creation note which this rotation sees is inside the
principal's current booking. The claim includes released pending records.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RP QPBXTC

namespace QAEncoder.Extent
variable {L : ℕ} {B D : Finset (Fin L)}

def Within (B : Finset (Fin L)) (a : QPBXT.LEx L) : Prop :=
  QPBXEncF.usubF a ≠ ∅ → ∃ q T S z z' b, QPBXEncG.atP a q = some (.un (.conj T) S z z' b) ∧
    QPBXEncF.usubF (.un (.conj T) S z z' b) = QPBXEncF.usubF a ∧ ∀ m, Mark m b → m.ext ⊆ B

theorem Within.mono {a : QPBXT.LEx L} (h : Within B a) (hd : B ⊆ D) : Within D a := by
  intro hn
  obtain ⟨q,T,S,z,z',b,hq,hh,hm⟩ := h hn
  exact ⟨q,T,S,z,z',b,hq,hh,fun m hx => (hm m hx).trans hd⟩

private def Bounds (B : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ cut a, a ∈ labelingsC (stdPlanC cut) e → ∀ m, Mark m a.toL → m.ext ⊆ B

private theorem Bounds.mono {e : CEx L} (h : Bounds B e) (hd : B ⊆ D) : Bounds D e :=
  fun c a ha m hm => (h c a ha m hm).trans hd

private theorem tag (d : QPBXM.Note L) (hd : d.ext = B) {e : CEx L} (h : Bounds B e) :
    Bounds B (.note d e) := by
  intro cut a ha m hm
  rw [labelingsC] at ha
  split at ha
  · obtain rfl := List.mem_singleton.mp ha; cases hm
  · obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    change (d = m ∧ isWord b.toL) ∨ Mark m b.toL at hm
    rcases hm with ⟨rfl,_⟩ | hm
    · exact hd.subset
    · exact h cut b hb m hm

private theorem rotate (T : Op L) {e : CEx L} (h : Bounds B e) : Bounds B (.conj T e) := by
  intro cut a ha m hm
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact h cut b hb m hm

private theorem word {c s n sh} : Bounds B (.word c s n sh) := by
  intro cut a ha m hm
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := QPBXLabInj.mem_labelingsC_word ha
  cases hm

private theorem outside {e : CEx L} (h : ∀ cut, labelingsC (stdPlanC cut) e = [.opq e]) :
    Bounds B e := by
  intro cut a ha m hm
  rw [h,List.mem_singleton] at ha
  subst a
  cases hm

private structure Ledger {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Bounds (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ i, Bounds (Y.st.part.phys (Y.st.pend.entry i).base) (e.pend i)

private theorem pass (P : Params) (k : ℕ) {Y : GState L} {e : CExP Y}
    (h : Ledger e) : Ledger (e.pass P k) where
  ord := by
    intro x
    refine tag (e := cexPassOrd P k e x) (QPBXM.ordNote (gpassZ P Y) x) rfl ?_
    rcases x with i | w
    · exact h.ord i.1
    · exact word
  pend := by
    intro x
    refine tag (e := cexPassPend P k e x) (QPBXM.pendNote (gpassZ P Y) x) rfl ?_
    rcases x with ((q | i | w | w) | z)
    · exact h.pend q
    · exact outside (fun _ => rfl)
    · exact word
    · exact word
    · exact word

private theorem step {Z : GState L} {e : CExP Z} (g : GData Z) (h : Ledger e) :
    Ledger (e.step g) where
  ord := by
    intro x
    refine tag (e := cexStepOrd e g x) (QPBXM.ordNote g.out x) rfl ?_
    rcases x with i | q
    · exact rotate _ ((h.ord _).mono (Partition.phys_subset_rebook Z.st.part g.part _))
    · exact rotate _ ((h.pend _).mono (Partition.phys_subset_rebook Z.st.part g.part _))
  pend q := tag (QPBXM.pendNote g.out q) rfl
    (rotate _ ((h.pend _).mono (Partition.phys_subset_rebook Z.st.part g.part _)))

private theorem run (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) :
    ∀ j, Ledger (texCAt F γ ω L j)
  | 0 => by
    constructor <;> intro x <;> exact tag _ rfl (outside (fun _ => rfl))
  | j+1 => step _ (pass _ j (run F γ ω L j))

private def Core (B : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ cut a, a ∈ labelingsC (stdPlanC cut) e → Within B a.toL

private theorem skip {a : CLEx L} (h : Within B a.toL) (k : QPBXT.UKind L) (z z' : Config L) :
    Within B (CLEx.un k ∅ z z' a).toL := by
  have he : QPBXEncF.usubF (CLEx.un k ∅ z z' a).toL = QPBXEncF.usubF a.toL := by
    rw [CLEx.toL, QPBXEncF.usubF, QPBXBitsGeo.img_empty, empty_union]
  intro hn
  obtain ⟨q,T,S,u,v,b,hq,hh,hm⟩ := h (he ▸ hn)
  exact ⟨0::q,T,S,u,v,b,by rw [CLEx.toL,QPBXEncG.atP]; exact hq,hh.trans he.symm,hm⟩

private theorem stamped {e : CEx L} (d : QPBXM.Note L) (h : Core B e) : Core B (.note d e) := by
  intro cut a ha
  rw [labelingsC] at ha
  split at ha
  · obtain rfl := List.mem_singleton.mp ha
    exact fun hn => (hn rfl).elim
  · obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    exact skip (h cut b hb) _ _ _

private theorem rotated {e : CEx L} (T : Op L) (h : Bounds B e) : Core B (.conj T e) := by
  intro cut a ha _
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact ⟨[],T,_,_,_,_,QPBXEncG.atP_nil _,rfl,h cut b hb⟩

private theorem from_step {Z : GState L} {e : CExP Z} (g : GData Z) (h : Ledger e)
    (x : g.out.st.ord.idx) : Core (g.out.st.part.phys (g.out.st.ord.entry x).book)
      ((e.step g).ord x) := by
  refine stamped (e := cexStepOrd e g x) (QPBXM.ordNote g.out x) ?_
  rcases x with i | q
  · exact rotated _ ((h.ord _).mono (Partition.phys_subset_rebook Z.st.part g.part _))
  · exact rotated _ ((h.pend _).mono (Partition.phys_subset_rebook Z.st.part g.part _))

private theorem ordinary (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L k : ℕ)
    (i : (QPT2Cover.St F γ ω L k).ord.idx) : Core ((QPT2Cover.St F γ ω L k).part.phys
      ((QPT2Cover.St F γ ω L k).ord.entry i).book) ((texCAt F γ ω L k).ord i) := by
  cases k with
  | zero =>
    apply stamped
    intro cut a ha
    obtain rfl := List.mem_singleton.mp ha
    exact fun hn => (hn rfl).elim
  | succ k => exact from_step _ (pass _ k (run F γ ω L k)) i

theorem principal (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L k : ℕ)
    (i : (QPT2Cover.St F γ ω L k).ord.idx) (cut : QPBXM.Note L → Bool) (a : CLEx L)
    (ha : a ∈ labelingsC (stdPlanC cut) (.offd ((texCAt F γ ω L k).ord i))) :
    Within ((QPT2Cover.St F γ ω L k).part.phys ((QPT2Cover.St F γ ω L k).ord.entry i).book) a.toL := by
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact skip (ordinary F γ ω L k i cut b hb) _ _ _

end QAEncoder.Extent
