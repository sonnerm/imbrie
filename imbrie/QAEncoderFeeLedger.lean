import imbrie.QAEncoderFeeRoute
import imbrie.QAEncoderRetirement

/-! # Tree occurrence bookkeeping for connector changes -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX PX.PW

namespace QAEncoder.Fees
variable {L k m : ℕ} {f : Frame L} {cut : QPBXM.Note L → Bool} {root y : QUBxTree.AT} {cls R R' : Launch.Path → Prop}
variable {e : QPBXTC.CEx L}

structure Model (L : ℕ) where
  f : Frame L
  cut : QPBXM.Note L → Bool
  root : QUBxTree.AT
  cls : Launch.Path → Prop

variable {d : Model L}

def Budget (d : Model L) (k : ℕ) (R : Launch.Path → Prop) (y : QUBxTree.AT) (e : QPBXTC.CEx L) : Prop :=
  ∀ v, QUY1Tree.sub d.root v = some y → QPBXTC.TL d.root d.cut d.cls v e → Due d.f d.cut k R e y.mass

structure Ledger (d : Model L) (k m : ℕ) {Y : GState L} (T : QUBxTree.Trees Y) (e : QPBXTC.CExP Y) : Prop where
  ord : ∀ i, Budget d k Free (T.ord i) (e.ord i)
  pend : ∀ q, Budget d k (fun p => Pending d.f k m p Y q) (T.pend q) (e.pend q)
  atom : ∀ i, Budget d k Free (T.atom i) (e.atom i)

theorem Budget.tag {b : QPBXM.Note L} (h : Budget d k R y e)
    (hd : ∀ p, R p → R (p ++ [0])) : Budget d k R y (.note b e) := by
  intro v hv ht
  cases ht with
  | noteCut hc _ => exact Due.hidden (by simp only [QPBXTC.labelingsC,QPBXTC.stdPlanC,hc,↓reduceIte])
  | note _ he _ => exact (h v hv he).tag hd

theorem Budget.stamp {b : QPBXM.Note L} (h : Budget d k Free y e) :
    Budget d k Free y (.note b e) := h.tag (fun _ _ => True.intro)

theorem Budget.rotate {V : Op L} (h : Budget d k R y e) (hj : k < d.f.j)
    (hv : QPBXEncF.ndS V ⊆ QPBXT.img (d.f.N k))
    (hr : ∀ p, Age.High d.f.τ p (k+1) → R' p → R (p ++ [0])) :
    Budget d (k+1) R' y (.conj V e) := by
  intro v hy ht
  cases ht with | conj he => exact (h v hy he).rotate hj hv hr

theorem Budget.pinch (h : Budget d k Free y e) :
    Budget d k Free (.split true y) (.pinch e) := by
  intro v hv ht
  cases ht with | pinch _ he => exact (h _ (QPBXTCSel.sub_child hv 0) he).pinch

theorem Budget.offd (h : Budget d k Free y e) :
    Budget d k Free (.split false y) (.offd e) := by
  intro v hv ht
  cases ht with
  | offd _ he => exact (h _ (QPBXTCSel.sub_child hv 0) he).offd
  | crowd hh _ => rw [hv] at hh; cases hh

theorem Budget.crowd {ms c iv} :
    Budget d k Free (.leaf .crowd ms c iv) (.offd e) := by
  intro v hv ht
  cases ht with
  | offd hh _ => rw [hv] at hh; cases hh
  | crowd _ hc => exact Due.offd (Due.hidden (by simp only [QPBXTC.labelingsC,QPBXTC.stdPlanC,hc,↓reduceIte]))

theorem Budget.blank (h : QPBXTC.labelingsC (QPBXTC.stdPlanC d.cut) e = [.opq e]) :
    Budget d k R y e := fun _ _ _ => Due.hidden h

theorem Budget.raise {s : ℕ} (h : Budget d k R y e) (hs : k ≤ s) (hr : ∀ p, R' p → R p) :
    Budget d s R' y e := fun v hv ht => (h v hv ht).weaken hs le_rfl hr

theorem Budget.step {Y : GState L} {P : Params} {g : GData Y} {T : QUBxTree.Trees Y} {E : QPBXTC.CExP Y}
    (h : Ledger d k (P.b Y.st.k) T E) (hg : IsGated P g) (hj : k < d.f.j)
    (hv : QPBXEncF.ndS (g.Tall : Op L) ⊆ QPBXT.img (d.f.N k)) (hn : New g (d.f.N k)) :
    Ledger d (k+1) (P.b Y.st.k) (QUBxTree.stepTrees g T) (E.step g) where
  ord := by
    rintro (i | q)
    · exact ((h.ord i).rotate hj hv (fun _ _ _ => True.intro)).stamp
    · exact ((h.pend q.1).rotate hj hv (fun _ hh _ =>
        Pending.release hg hn q hj hh.zero)).stamp
  pend q := by
    refine Budget.tag (Budget.rotate (h.pend q.1) hj hv ?_) (fun _ hr => hr.down)
    exact fun _ _ hr => (Pending.stay hg q
      (hr.weaken (Nat.le_succ k) le_rfl)).down
  atom := by
    rintro (a | t)
    · exact ((h.atom a.1).raise (Nat.le_succ _) (fun _ _ => True.intro)).stamp
    · exact Budget.stamp (Budget.blank rfl)

end QAEncoder.Fees
