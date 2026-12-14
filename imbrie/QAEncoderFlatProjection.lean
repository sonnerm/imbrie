import imbrie.QAEncoderProjection
import imbrie.QPBXTermsCRun

/-! # Projection of the current booking into the creation note

The birth of a coarser partition may enlarge the physical support of a
moving summand. Its image in the final partition is unchanged by rebooking.
Thus every such motion lies in view of the first slotted rotation.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RP QPBXTC

namespace QAEncoder.Flat.View
variable {L : ℕ} {B D : Finset (Fin L)}

variable {X : State L}

theorem rebook (P Q : Partition L) (h : Q.Refines X.part) (B : Finset (Fin P.n)) :
    QPCodex.windowCells X (Q.phys (P.rebook Q B)) ⊆ QPCodex.windowCells X (P.phys B) := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨y,hy⟩ := (mem_filter.mp ((Q.mem_phys).mp hx)).2
  obtain ⟨hc,hy⟩ := mem_inter.mp hy
  exact mem_image.mpr ⟨y,hy,QPBXTCCover.rootCell_eq_of_SC ((QPBXTCCover.SC.of_cell hc (Q.mem_cellOf x)).mono h)⟩

def Bounds (X : State L) (B : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ cut a, a ∈ labelingsC (stdPlanC cut) e → ∀ m, Mark m a.toL →
    QPCodex.windowCells X B ⊆ QPCodex.windowCells X m.ext

theorem Bounds.mono {e : CEx L} (h : Bounds X B e)
    (hd : QPCodex.windowCells X D ⊆ QPCodex.windowCells X B) : Bounds X D e :=
  fun c a ha m hm => hd.trans (h c a ha m hm)

private theorem tag (d : QPBXM.Note L) (hd : d.ext = B) {e : CEx L} (h : Bounds X B e) :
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

structure Ledger (X : State L) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, Bounds X (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ i, Bounds X (Y.st.part.phys (Y.st.pend.entry i).base) (e.pend i)

private theorem pass (P : Params) (k : ℕ) {Y : GState L} {e : CExP Y}
    (h : Ledger X e) : Ledger X (e.pass P k) where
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

private theorem step {Z : GState L} {e : CExP Z} (g : GData Z) (hR : g.part.Refines X.part) (h : Ledger X e) :
    Ledger X (e.step g) where
  ord := by
    intro x
    refine tag (e := cexStepOrd e g x) (QPBXM.ordNote g.out x) rfl ?_
    rcases x with i | q
    · exact rotate _ ((h.ord _).mono (rebook Z.st.part g.part hR _))
    · exact rotate _ ((h.pend _).mono (rebook Z.st.part g.part hR _))
  pend q := tag (QPBXM.pendNote g.out q) rfl
    (rotate _ ((h.pend _).mono (rebook Z.st.part g.part hR _)))

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {ω : Disorder} {j : ℕ}
variable (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)


include h in
private theorem run : ∀ k ≤ j, Ledger (QPT2Cover.St F γ ω L j) (texCAt F γ ω L k)
  | 0, _ => by
    constructor <;> intro x <;> exact tag _ rfl (outside (fun _ => rfl))
  | k+1, hk => step _ (Projection.coarsening h hk) (pass _ k (run k (Nat.le_of_succ_le hk)))

include h in
theorem after_pass (k : ℕ) (hk : k ≤ j) :
    Ledger (QPT2Cover.St F γ ω L j) ((texCAt F γ ω L k).pass (F.Pr γ ω) k) :=
  pass _ k (run h k hk)

end QAEncoder.Flat.View
