import imbrie.QAEncoderTrace
import imbrie.QPCodexCellRule

/-! # First-pass event sequence of the 3Q encoder

Read events use the same oriented targets and cursor as the two-pass encoder.
Every colleague is visited in the prescribed greedy topological order.
The decomposition records the actual and omitted part of each rotation.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL QPCodex.CellRule

namespace QAEncoder.Trace
variable {L : ℕ}

abbrev Pass := List QPT2Code.Flow × List QPT2Code.Flow × Label

def cursor (c : ℤ) (W : Finset ℤ) : ℤ := if h : W.Nonempty then W.min' h else c

def slot (o : Bool) (W T T' : Finset ℤ) (t : Tape) : Tape :=
  Event.read W (if o then T' else T) :: (t ++ [Event.read W (if o then T else T')])

def plain (A : Finset ℤ) : Event := Event.move A ∅ (QPBXFlow.hullLen A)

def coll (J : Finset ℤ) (t : Tape) : Tape :=
  plain J :: (t ++ [plain J])

def port (T : Op L) (N : Finset (Fin L)) (U R A : Finset ℤ) : Event :=
  let K := A ∩ mask T N U R
  Event.move K ((A ∩ (U ∩ QPBXEncF.ndS T)) \ K)
    (∑ G ∈ QPBXEncF.grp (QPBXEncF.ndS T) K, QPBXFlow.hullLen G)

def unary (k : QPBXT.UKind L) (N : Finset (Fin L)) (U R I O : Finset ℤ) (t : Tape) : Tape :=
  match k with
  | QPBXT.UKind.conj T => port T N U R I :: (t ++ [port T N U R O])
  | _ => t

def Matches (t : Tape) (f : Label → Pass) : Prop :=
  ∀ (r : Label), run t r = (QPBXFlow.winL (f r).1, (f r).2.2)

theorem matches_slot (o : Bool) (c : ℤ) (W T T' : Finset ℤ) {t : Tape}
    {f : ℤ → Label → Pass} (h : Matches t (f (cursor c W)))
    (rows : ℤ → List (ℕ × ℤ × ℕ)) :
    Matches (slot o W T T' t) (fun r => QPBXEncF.slotF o c r W T T' f rows) := by
  intro r
  unfold Matches at h
  obtain ⟨hx, hy⟩ := QPBXEncFChk.slotF_eq o c r W T T' f rows
  rw [hx, hy]
  simp only [slot, run, run_append, h, cursor, Nat.add_zero, Nat.add_assoc]

theorem matches_coll (o : Bool) (J : Finset ℤ) (c : ℤ) (W T T' : Finset ℤ) {t : Tape}
    {f : ℤ → Label → Pass} (h : Matches t (f (cursor c W))) :
    Matches (coll J (slot o W T T' t)) (fun r => QPBXEncF.collF o J c r W T T' f) := by
  intro r
  have hh := matches_slot o c W T T' h (fun _ => [])
  unfold Matches at hh
  simp only [coll, plain, run, run_append, hh, QPBXEncF.collF, QPBXFlow.winL_append,
    QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXEncF.winF_portOf, Nat.add_zero, Nat.add_assoc]

theorem matches_unary (k : QPBXT.UKind L) (N : Finset (Fin L)) (U R I O : Finset ℤ) (c : ℤ)
    {t : Tape} {f : Label → Pass} (h : Matches t f) :
    Matches (unary k N U R I O t) (fun r => unF3 k N U R I O c r f) := by
  intro r
  unfold Matches at h
  cases k with
  | conj =>
    simp only [unary, port, run, run_append, h, unF3, QPBXFlow.winL_append,
      QPBXEncF.winL_portsG, Nat.add_zero, Nat.add_assoc]
  | _ => exact h r

theorem matches_spine {m : ℕ} (a : Fin m → ℤ) {ts : Fin m → Tape}
    {f : Fin m → ℤ → Label → Pass} (h : ∀ i, Matches (ts i) (f i (a i))) :
    ∀ (is : List (Fin m)) (c : ℤ), Matches (List.flatMap ts is) (QPBXLab.spineO f a is c)
  | [], _, _ => by simp [run, QPBXLab.spineO, QPBXFlow.winL_nil]
  | i :: is, c, r => by
    have ih := matches_spine a h is (a i)
    have hi := h i
    unfold Matches at hi ih
    simp only [List.flatMap_cons, run_append, hi, ih, QPBXLab.spineO, QPBXFlow.winL_cons,
      QPBXLab.winF_node, QPBXFlow.winL_append, QPBXFlow.winL_nil, Nat.add_zero]

variable (cells : Cells L) (p : ℕ → Config L) (U : Finset ℤ) (g : QPBXEncF.Gd)

def wordFactor (pos : List ℕ) (a : QPBXT.LEx L) (S : Finset (Fin L)) (z z' : Config L)
    (c : ℤ) (t : ℤ → Tape) : Tape :=
  let J := (g.chI pos \ dropped (cells pos) U a) ∩ (QPBXT.img S ∪ QPBXEncF.usubF a)
  coll J (slot (g.ori pos) (QPBXT.img S) (QPBXT.tgt S z (p 0)) (QPBXT.tgt S z' (p 0))
    (t (cursor c (QPBXT.img S))))

def code : QPBXT.LEx L → List ℕ → ℤ → Tape
  | QPBXT.LEx.opq e, pos, _ => [plain (g.chI pos ∩ (U ∩ QPBXEncF.ndS (QPBXT.TEx.teval e)))]
  | QPBXT.LEx.un k S z z' a, pos, c =>
    unary k (cells pos) U (QPBXT.img S ∪ QPBXEncF.reachF U a) (g.chI pos) (g.chO pos)
      (slot (g.ori pos) (QPBXT.img S) (QPBXT.tgt S z (QPBXT.slotPlus p k))
        (QPBXT.tgt S z' (QPBXT.slotPlus p k))
        (code a (pos ++ [0]) (cursor c (QPBXT.img S))))
  | QPBXT.LEx.word _ S₀ z₀ z₀' a m S z z' as, pos, c =>
    let anc := QPBXEncFInj.ancW c S₀ a S as
    let ord := QPBXEncF.topoF
      (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S₀ a S as)) anc
    let ts : Fin (m+1) → Tape :=
      Fin.cases
        (slot (g.ori (pos ++ [0])) (QPBXT.img S₀) (QPBXT.tgt S₀ z₀ (p 0)) (QPBXT.tgt S₀ z₀' (p 0))
          (code a (pos ++ [0]) (cursor (anc 0) (QPBXT.img S₀))))
        (fun i : Fin m => wordFactor cells p U g (pos ++ [Fin.val i+1]) (as i) (S i) (z i) (z' i)
          (anc (Fin.succ i)) (code (as i) (pos ++ [Fin.val i+1])))
    List.flatMap ts ord

theorem matches_code (val : QPT2Cat.KRow → ℝ) (keep : QPBXT.SInfo L → QPT2Cat.KRow → Bool) :
    ∀ (a : QPBXT.LEx L) (pos : List ℕ) (c : ℤ),
      Matches (code cells p U g a pos c) (flF3 cells p val keep U g a pos c)
  | QPBXT.LEx.opq _, _, _, _ => by
    simp [code, plain, run, flF3, QPBXFlow.winL_cons, QPBXFlow.winL_nil, QPBXEncF.winF_portOf]
  | QPBXT.LEx.un k S z z' a, pos, c, r => by
    rw [code, flF3]
    exact matches_unary k _ _ _ _ _ c (matches_slot _ c _ _ _
      (matches_code val keep a (pos ++ [0]) _) (QPBXT.nodeRows p val keep k z z')) r
  | QPBXT.LEx.word cc S₀ z₀ z₀' a m S z z' as, pos, c, r => by
    let anc := QPBXEncFInj.ancW c S₀ a S as
    let ord := QPBXEncF.topoF
      (QPBXEncFInj.edgeW (fun i => g.side (pos ++ [i])) (QPBXEncFInj.rchW U S₀ a S as)) anc
    rw [code, flF3_word, QPBXFlow.winL_append, QPBXEncF.winL_hdrF, Nat.zero_add]
    dsimp only
    refine matches_spine anc (f := facW3 p val keep cells U g pos S₀ z₀ z₀' a S z z' as)
      ?_ ord c r
    intro i
    cases i using Fin.cases with
    | zero =>
      exact matches_slot _ (anc 0) _ _ _ (matches_code val keep a (pos ++ [0]) _) (fun _ => [])
    | succ k =>
      exact matches_coll _ _ (anc (Fin.succ k)) _ _ _
        (matches_code val keep (as k) (pos ++ [Fin.val k+1]) _)

end QAEncoder.Trace
