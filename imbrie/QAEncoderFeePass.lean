import imbrie.QAEncoderFeeGen
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCAsm
import imbrie.QPBXTermsCRun
import imbrie.QUBxTree

/-! # The connector budget is preserved by the full weak pass -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX PX.PW QPBXTC QUBxTree

namespace QAEncoder.Fees
variable {L k m n : ℕ} {d : Model L} {Y : GState L} {T : Trees Y} {e : CExP Y} {P : Params}
variable (h : Ledger d k m T e) (hs : Stage d P k m T e)

include h in
theorem Ledger.seed (P : Params) (s : Weak.Seed P Y.st) :
    Budget d k Free (seedT P T s) (cseedEx P k e s) := by
  obtain ⟨⟨i,κ⟩,_⟩ := s
  cases κ
  · exact h.ord i
  · exact (h.ord i).pinch
  · exact (h.ord i).offd
  · exact Budget.blank rfl
  · exact h.ord i

include h hs

theorem Ledger.word {ys : AT} {s : CEx L} {c sk iv anchor coeff}
    {R R' : Launch.Path → Prop} (w : Fin n → Weak.AccIx P Y.st)
    (he : ∀ v, QUY1Tree.sub d.root v = some ys → TL d.root d.cut d.cls v s →
      Normal d.f d.cut k R s ys.mass)
    (hr : ∀ p, R' p → R (p ++ [0])) :
    Budget d k R' (.word c sk iv anchor ys (gensOf P T w))
      (.word coeff s n (fun i => cshellEx P k e (w i))) := by
  intro p hp ht
  cases ht with
  | word _ hseed hgens =>
    rw [AT.mass,gens_mass]
    exact word_due (he _ (QPBXTCSel.sub_child hp 0) hseed) hr
      (h.gens hs w _ (QPBXTCSel.sub_child hp 1) hgens)

theorem Ledger.passWord (w : Weak.Word P Y.st) :
    Budget d k Free (wordT P T w) (cwordEx P k e w) :=
  h.word hs w.2.1.2 (fun p hp ht =>
    (hs.seed w.2.1.1).normal (h.seed P _ p hp ht)) (fun _ _ => True.intro)

theorem Ledger.pass (hm : m ≤ P.b Y.st.k) :
    Ledger d k (P.b Y.st.k) (passTrees P T) (e.pass P k) where
  ord := by
    rintro (i | w)
    · exact (h.ord i.1).stamp
    · exact (h.passWord hs w.1).stamp
  pend := by
    intro q
    refine Budget.tag (e := cexPassPend P k e q) ?_ (fun _ hr => hr.down)
    rcases q with ((q | i | w | w) | z)
    · exact (h.pend q).raise le_rfl (fun _ hr => (Pending.word hr).weaken le_rfl hm)
    · exact Budget.blank rfl
    · exact (h.passWord hs w.1).raise le_rfl (fun _ _ => True.intro)
    · exact h.word hs w.shells (fun v hv ht => hs.pend w.seed (h.pend w.seed v hv ht))
        (fun _ hr => ((Pending.word (q := w.seed) hr).weaken le_rfl hm).down)
    · exact h.word hs z.shells (R := Free)
        (fun _ _ _ => (hs.res z.seed z.seed_sel).normal (Due.hidden rfl)) (fun _ _ => True.intro)
  atom := by
    rintro (a | i)
    · exact (h.atom a).stamp
    · exact (h.ord i.1).pinch.stamp

end QAEncoder.Fees
