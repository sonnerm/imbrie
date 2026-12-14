import imbrie.QAEncoderFeeStage
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QUBxTree

/-! # Billing each occurrence of a selected shell and its connectors -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW QPBXTC QUBxTree

namespace QAEncoder.Fees
variable {L k m n : ℕ} {d : Model L} {Y : GState L} {T : Trees Y} {e : CExP Y} {P : Params}
variable (h : Ledger d k m T e) (hs : Stage d P k m T e)

include h in
theorem Ledger.main (P : Params) (i : Y.st.ord.idx) :
    Budget d k Free (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split
  · exact Budget.crowd
  · exact (h.ord i).offd

include h hs

theorem Ledger.connectors : ∀ (l : List Y.st.aIdx) (p : Launch.Path),
    QUY1Tree.sub d.root p = some (cChain (l.map T.atom)) →
    TLC d.root d.cut d.cls p (l.map e.atom) →
    ∀ i ∈ l, Contribute d k (e.atom i) (T.atom i).mass
  | [], _, _, _, _, hi => by cases hi
  | a :: l, p, hp, ht, i, hi => by
    cases ht with
    | cons _ he hr =>
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hs.connector i (h.atom i _ (QPBXTCSel.sub_child hp 0) he)
      · exact Ledger.connectors l _ (QPBXTCSel.sub_child hp 1) hr i hi

def expense (P : Params) (T : Trees Y) (a : Weak.AccIx P Y.st) :=
  (genOf P T a).pr.mass + (genOf P T a).cs.mass

omit h hs in
theorem expense_eq (P : Params) (T : Trees Y) (a : Weak.AccIx P Y.st) :
    expense P T a = (prinT P T a.1.1).mass +
      ∑ i : Fin a.1.2.conns.length, (T.atom (a.1.2.conns.get i)).mass := by
  simp only [expense,genOf,QUBxTreeRun.mass_cChain]
  rw [← QPBXTCLink.ofFn_get_map a.1.2.conns T.atom,List.map_ofFn,List.sum_ofFn]
  rfl

theorem Ledger.generators : ∀ (l : List (Weak.AccIx P Y.st)) (p : Launch.Path),
    QUY1Tree.sub d.root p = some (gChain (l.map (genOf P T))) →
    TLG d.root d.cut d.cls p (l.map (cshellEx P k e)) →
    ∀ a ∈ l, Payroll d.f d.cut k (cshellEx P k e a) (expense P T a)
  | [], _, _, _, _, ha => by cases ha
  | a :: l, p, hp, ht, b, hb => by
    change TLG _ _ _ _ (.shell _ _ _ (.offd (e.ord a.1.1)) _ _
      (fun i => e.atom (a.1.2.conns.get i)) :: l.map (cshellEx P k e)) at ht
    cases ht with
    | cons _ hp' hc hr =>
      rcases List.mem_cons.mp hb with rfl | hb
      · have hh := h.main P b.1.1 _ (QPBXTCSel.sub_child hp 0) hp'
        have hcs := h.connectors hs b.1.2.conns _ (QPBXTCSel.sub_child hp 1) (by
          rw [QPBXTCLink.ofFn_get_map] at hc
          exact hc)
        rw [expense_eq]
        exact shell_payroll ((hs.main b.1.1).offd.normal hh) rfl
          (fun i => hcs _ (List.get_mem _ _))
      · exact Ledger.generators l _ (QPBXTCSel.sub_child hp 2) hr b hb

omit h hs in
theorem gens_mass (P : Params) (T : Trees Y) (w : Fin n → Weak.AccIx P Y.st) :
    (gensOf P T w).mass = ∑ i, expense P T (w i) := by
  simp only [gensOf,QUBxTreeRun.mass_gChain,List.map_ofFn,List.sum_ofFn]
  rfl

theorem Ledger.gens (w : Fin n → Weak.AccIx P Y.st) (p : Launch.Path)
    (hp : QUY1Tree.sub d.root p = some (gensOf P T w))
    (ht : TLG d.root d.cut d.cls p (List.ofFn fun i => cshellEx P k e (w i))) :
    ∀ i, Payroll d.f d.cut k (cshellEx P k e (w i)) (expense P T (w i)) := by
  have he : (List.ofFn fun i => cshellEx P k e (w i)) = (List.ofFn w).map (cshellEx P k e) := by
    rw [List.map_ofFn]; rfl
  rw [he] at ht
  exact fun i => h.generators hs _ p hp ht (w i) (List.mem_ofFn.mpr ⟨i,rfl⟩)

end QAEncoder.Fees
