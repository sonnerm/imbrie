import imbrie.QAEncoderVision
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTermsCRun
import imbrie.QPBXEncF
import imbrie.QPBXEncG
import imbrie.QPCodexLiveWindowF3

/-! # Projection of the current booking into the creation note

The birth of a coarser partition may enlarge the physical support of a
moving summand. Its image in the final partition is unchanged by rebooking.
Thus every such motion lies in view of the first slotted rotation.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RP QPT2Cover
open QPBXM QPBXTC QPBXEncF QPBXEncG QPCodex

namespace QAEncoder.Projection
variable {L : ℕ} {B D : Finset (Fin L)}

variable {X : State L}

private theorem rebook (P Q : Partition L) (h : Q.Refines X.part) (B : Finset (Fin P.n)) :
    windowCells X (Q.phys (P.rebook Q B)) ⊆ windowCells X (P.phys B) := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨y,hy⟩ := (mem_filter.mp ((Q.mem_phys).mp hx)).2
  obtain ⟨hc,hy⟩ := mem_inter.mp hy
  exact mem_image.mpr ⟨y,hy,QPBXTCCover.rootCell_eq_of_SC ((QPBXTCCover.SC.of_cell hc (Q.mem_cellOf x)).mono h)⟩

def Within (X : State L) (B : Finset (Fin L)) (a : QPBXT.LEx L) : Prop :=
  usubF a ≠ ∅ → ∃ q T S z z' b, atP a q = some (.un (.conj T) S z z' b) ∧
    usubF (.un (.conj T) S z z' b) = usubF a ∧ ∀ m, Mark m b → windowCells X B ⊆ windowCells X m.ext

private def Bounds (X : State L) (B : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ cut a, a ∈ labelingsC (stdPlanC cut) e → ∀ m, Mark m a.toL → windowCells X B ⊆ windowCells X m.ext

private theorem Bounds.mono {e : CEx L} (h : Bounds X B e) (hd : windowCells X D ⊆ windowCells X B) : Bounds X D e :=
  fun c a ha m hm => hd.trans (h c a ha m hm)

private theorem tag (d : Note L) (hd : d.ext = B) {e : CEx L} (h : Bounds X B e) :
    Bounds X B (.note d e) := by
  intro cut a ha m hm
  rw [labelingsC] at ha
  split at ha
  · obtain rfl := List.mem_singleton.mp ha; cases hm
  · obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    change (d = m ∧ isWord b.toL) ∨ Mark m b.toL at hm
    rcases hm with ⟨rfl,_⟩ | hm
    · rw [hd]
    · exact h cut b hb m hm

private theorem rotate (T : Op L) {e : CEx L} (h : Bounds X B e) : Bounds X B (.conj T e) := by
  intro cut a ha m hm
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact h cut b hb m hm

private theorem word {c s n sh} : Bounds X B (.word c s n sh) := by
  intro cut a ha m hm
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := QPBXLabInj.mem_labelingsC_word ha
  cases hm

private theorem outside {e : CEx L} (h : ∀ cut, labelingsC (stdPlanC cut) e = [.opq e]) :
    Bounds X B e := by
  intro cut a ha m hm
  rw [h,List.mem_singleton] at ha
  subst a
  cases hm

private structure Ledger (X : State L) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Bounds X (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ i, Bounds X (Y.st.part.phys (Y.st.pend.entry i).base) (e.pend i)

private theorem pass (P : Params) (k : ℕ) {Y : GState L} {e : CExP Y}
    (h : Ledger X e) : Ledger X (e.pass P k) where
  ord := by
    intro x
    refine tag (e := cexPassOrd P k e x) (ordNote (gpassZ P Y) x) rfl ?_
    rcases x with i | w
    · exact h.ord i.1
    · exact word
  pend := by
    intro x
    refine tag (e := cexPassPend P k e x) (pendNote (gpassZ P Y) x) rfl ?_
    rcases x with ((q | i | w | w) | z)
    · exact h.pend q
    · exact outside (fun _ => rfl)
    · exact word
    · exact word
    · exact word

private theorem step {Z : GState L} {e : CExP Z} (g : GData Z) (hR : g.part.Refines X.part) (h : Ledger X e) :
    Ledger X (e.step g) where
  ord := by
    intro x
    refine tag (e := cexStepOrd e g x) (ordNote g.out x) rfl ?_
    rcases x with i | q
    · exact rotate _ ((h.ord _).mono (rebook Z.st.part g.part hR _))
    · exact rotate _ ((h.pend _).mono (rebook Z.st.part g.part hR _))
  pend q := tag (pendNote g.out q) rfl
    (rotate _ ((h.pend _).mono (rebook Z.st.part g.part hR _)))

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {ω : Disorder} {j : ℕ}
variable (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)

include h in
theorem coarsening {s : ℕ} (hsj : s ≤ j) :
    (St F γ ω L s).part.Refines (St F γ ω L j).part := by
  induction j, hsj using Nat.le_induction with
  | base => exact Partition.Refines.refl _
  | succ j _ ih =>
    apply ih.trans
    have hg := safeZ_isGated (L := L) (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (PX.SH.withRq_valid F.bp h.valid).a_mono (F.runAt γ ω L j).1 (F.runAt γ ω L j).2
    exact hg.strong.coarsen

include h in
private theorem run : ∀ k ≤ j, Ledger (St F γ ω L j) (texCAt F γ ω L k)
  | 0, _ => by
    constructor <;> intro x <;> exact tag _ rfl (outside (fun _ => rfl))
  | k+1, hk => step _ (coarsening h hk) (pass _ k (run k (Nat.le_of_succ_le hk)))

def Core (X : State L) (B : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ cut a, a ∈ labelingsC (stdPlanC cut) e → Within X B a.toL

private theorem skip {a : CLEx L} (h : Within X B a.toL) (k : QPBXT.UKind L) (z z' : Config L) :
    Within X B (CLEx.un k ∅ z z' a).toL := by
  have he : usubF (CLEx.un k ∅ z z' a).toL = usubF a.toL := by
    rw [CLEx.toL, usubF, QPBXBitsGeo.img_empty, empty_union]
  intro hn
  obtain ⟨q,T,S,u,v,b,hq,hh,hm⟩ := h (he ▸ hn)
  exact ⟨0::q,T,S,u,v,b,by rw [CLEx.toL,atP]; exact hq,hh.trans he.symm,hm⟩

private theorem stamped {e : CEx L} (d : Note L) (h : Core X B e) : Core X B (.note d e) := by
  intro cut a ha
  rw [labelingsC] at ha
  split at ha
  · obtain rfl := List.mem_singleton.mp ha
    exact fun hn => (hn rfl).elim
  · obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
    exact skip (h cut b hb) _ _ _

private theorem rotated {e : CEx L} (T : Op L) (h : Bounds X B e) : Core X B (.conj T e) := by
  intro cut a ha _
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact ⟨[],T,_,_,_,_,atP_nil _,rfl,h cut b hb⟩

private theorem from_step {Z : GState L} {e : CExP Z} (g : GData Z) (hR : g.part.Refines X.part) (h : Ledger X e)
    (x : g.out.st.ord.idx) : Core X (g.out.st.part.phys (g.out.st.ord.entry x).book)
      ((e.step g).ord x) := by
  refine stamped (e := cexStepOrd e g x) (ordNote g.out x) ?_
  rcases x with i | q
  · exact rotated _ ((h.ord _).mono (rebook Z.st.part g.part hR _))
  · exact rotated _ ((h.pend _).mono (rebook Z.st.part g.part hR _))

include h in
theorem ordinary (k : ℕ) (hk : k ≤ j) (i : (St F γ ω L k).ord.idx) :
    Core (St F γ ω L j) ((St F γ ω L k).part.phys
      ((St F γ ω L k).ord.entry i).book) ((texCAt F γ ω L k).ord i) := by
  cases k with
  | zero =>
    apply stamped
    intro cut a ha
    obtain rfl := List.mem_singleton.mp ha
    exact fun hn => (hn rfl).elim
  | succ k => exact from_step _ (coarsening h hk) (pass _ k (run h k (Nat.le_of_succ_le hk))) i

private theorem pend_step {Z : GState L} {e : CExP Z} (g : GData Z) (hR : g.part.Refines X.part)
    (h : Ledger X e) (i : g.out.st.pend.idx) :
    Core X (g.out.st.part.phys (g.out.st.pend.entry i).base) ((e.step g).pend i) :=
  stamped (pendNote g.out i) (rotated _ ((h.pend _).mono (rebook Z.st.part g.part hR _)))

include h in
theorem pending (k : ℕ) (hk : k ≤ j) (i : (St F γ ω L k).pend.idx) :
    Core (St F γ ω L j) ((St F γ ω L k).part.phys
      ((St F γ ω L k).pend.entry i).base) ((texCAt F γ ω L k).pend i) := by
  cases k with
  | zero =>
    apply stamped
    intro cut a ha
    obtain rfl := List.mem_singleton.mp ha
    exact fun hn => (hn rfl).elim
  | succ k => exact pend_step _ (coarsening h hk) (pass _ k (run h k (Nat.le_of_succ_le hk))) i

theorem Core.offd {e : CEx L} (h : Core X B e) : Core X B (.offd e) := by
  intro cut a ha
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact skip (h cut b hb) _ _ _

theorem Core.pinch {e : CEx L} (h : Core X B e) : Core X B (.pinch e) := by
  intro cut a ha
  obtain ⟨_,_,b,hb,rfl⟩ := QPBXLabInj.mem_unItems ha
  exact skip (h cut b hb) _ _ _

theorem visible {a : QPBXT.LEx L} {x : Fin L} (hx : x ∈ B) (ha : Within X B a)
    (hn : usubF a ≠ ∅) {τ : QPBXT.LEx L} {p : List ℕ} (hp : atP τ p = some a) :
    Sides.Visible (Vision.sights X τ x) p := by
  obtain ⟨q,T,S,z,z',b,hq,he,hm⟩ := ha hn
  have hr := (atP_append p τ a q hp).trans hq
  rw [← he] at hn
  refine ⟨p ++ q,mem_filter.mpr ⟨?_,_,_,_,_,_,hr,hn,?_⟩,List.prefix_append _ _⟩
  · simpa using Launch.rotation _ _ [] hr
  exact fun m h => hm m h (mem_image_of_mem _ hx)

end QAEncoder.Projection
