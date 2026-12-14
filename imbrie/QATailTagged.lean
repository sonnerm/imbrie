import imbrie.QATailSeed
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QUBxTree
import imbrie.QPBXTCLinkRun

/-! # Simultaneous tree and expression provenance for all word operands

Every non-opaque word remembers the exact pass where it was made. The
pending part of the invariant is required only when the whole origin
satisfies the disjointness test. This allows pending words to acquire
arbitrarily many generators before release.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL PX PX.PW PX.RP QPBXTC QUBxTree

namespace QATail.Seed

variable {L : ℕ}

abbrev Rel (L : ℕ) := AT → CEx L → Prop

variable {R : Rel L}

mutual
/-- **Joint match with the word formation clause** (structural; any expression over a leaf). -/
inductive TF (R : Rel L) : AT → CEx L → Prop
  | leaf {k : LK} {ms c : ℕ} {iv : Finset ℕ} {e : CEx L} : TF R (.leaf k ms c iv) e
  | note {y : AT} {m : QPBXM.Note L} {e : CEx L} : TF R y e → TF R y (.note m e)
  | conj {y : AT} {T : Op L} {e : CEx L} : TF R y e → TF R y (.conj T e)
  | pinch {y : AT} {e : CEx L} : TF R y e → TF R (.split true y) (.pinch e)
  | offd {y : AT} {e : CEx L} : TF R y e → TF R (.split false y) (.offd e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {c' : ℕ} {sk : SK} {iv : Finset ℕ}
      {x : ℕ} {ys gs : AT} : TF R ys s → TFG R gs (List.ofFn sh) →
      R (.word c' sk iv x ys gs) (.word c s n sh) →
      TF R (.word c' sk iv x ys gs) (.word c s n sh)
/-- Colleague lists. -/
inductive TFG (R : Rel L) : AT → List (CEx L) → Prop
  | nil : TFG R .gnil []
  | cons {σ : QPBXT.SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {rest : List (CEx L)} {d : ℕ} {iv : Finset ℕ}
      {x : ℕ} {pr csT r : AT} :
      TF R pr prin → TFC R csT (List.ofFn cs) → TFG R r rest →
        TFG R (.gcons d iv x pr csT r) (.shell σ c κ0 prin n nums cs :: rest)
/-- Connector lists. -/
inductive TFC (R : Rel L) : AT → List (CEx L) → Prop
  | nil : TFC R .cnil []
  | cons {e : CEx L} {rest : List (CEx L)} {y r : AT} : TF R y e → TFC R r rest → TFC R (.ccons y r) (e :: rest)
end


variable {K : Finset (Fin L)} {m : ℕ} {active : Prop}

structure TFInv (K : Finset (Fin L)) (m : ℕ) (active : Prop) (R : Rel L) {Y : GState L} (T : Trees Y) (e : CExP Y) : Prop where
  ord : ∀ i, TF R (T.ord i) (e.ord i)
  pend : ∀ q, (active → Clear K m Y q) → TF R (T.pend q) (e.pend q)
  atom : ∀ a, TF R (T.atom a) (e.atom a)

theorem tfc_map {α : Type*} (f : α → AT) (g : α → CEx L) (h : ∀ a, TF R (f a) (g a)) :
    ∀ l : List α, TFC R (cChain (l.map f)) (l.map g)
  | [] => .nil
  | a :: l => .cons (h a) (tfc_map f g h l)

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} (T : Trees Y) (e : CExP Y)
theorem tf_prin (hT : TFInv K m active R T e) (i : Y.st.ord.idx) :
    TF R (prinT P T i) (.offd (e.ord i)) := by
  unfold prinT
  split_ifs
  · exact .leaf
  · exact .offd (hT.ord i)

theorem tfg_gens (hT : TFInv K m active R T e) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    TFG R (gensOf P T w) (List.ofFn fun k => cshellEx P j e (w k)) := by
  unfold gensOf
  have he : (List.ofFn fun k => cshellEx P j e (w k)) = (List.ofFn w).map (cshellEx P j e) := by
    rw [List.map_ofFn]; rfl
  rw [he]
  generalize List.ofFn w = l
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    show TFG R (.gcons _ _ _ _ _ _) (cshExC P j e _ a.1.1 a.1.2 :: _)
    refine .cons (tf_prin P T e hT a.1.1) ?_ ih
    show TFC R (cChain (a.1.2.conns.map T.atom))
      (List.ofFn fun k : Fin a.1.2.conns.length => e.atom (a.1.2.conns.get k))
    rw [QPBXTCLink.ofFn_get_map a.1.2.conns e.atom]
    exact tfc_map _ _ hT.atom _

theorem tf_seed (hT : TFInv K m active R T e) (s : Weak.Seed P Y.st) :
    TF R (seedT P T s) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hT.ord i
  · exact .pinch (hT.ord i)
  · exact .offd (hT.ord i)
  · exact .leaf
  · exact hT.ord i


def qExpr (w : QWord P Y.st) : CEx L :=
  .word ((1 : ℝ) / w.1.factorial) (e.pend w.seed) w.1 (fun k => cshellEx P j e (w.shells k))

def zExpr (z : ZWord P Y.st) : CEx L :=
  .word z.coef (cresEx P j e z.seed) z.1 (fun k => cshellEx P j e (z.shells k))

structure Formation (K : Finset (Fin L)) (m : ℕ) (active : Prop) (R : Rel L) : Prop where
  ord : ∀ w, R (wordT P T w) (cwordEx P j e w)
  pend : ∀ w : QWord P Y.st, (active → Clear K m Y w.seed) →
    R (qwordT P T w) (qExpr P j e w)
  zero : ∀ z, R (zwordT P T z) (zExpr P j e z)

variable (hN : Formation P j T e K m active R)
include hN

theorem tf_word (hT : TFInv K m active R T e) (w : Weak.Word P Y.st) :
    TF R (wordT P T w) (cwordEx P j e w) :=
  .word (tf_seed P j T e hT w.2.1.1) (tfg_gens P j T e hT w.2.1.2) (hN.ord w)

theorem tf_pass (hT : TFInv K m active R T e) :
    TFInv K m active R (passTrees P T) (e.pass P j) where
  ord := fun x => by
    refine .note ?_
    rcases x with i | w
    · exact hT.ord i.1
    · exact tf_word P j T e hN hT w.1
  pend := fun x hx => by
    refine .note ?_
    rcases x with ((q | i | w | w) | z)
    · exact hT.pend q (fun h => Clear.old (hx h))
    · exact .leaf
    · exact tf_word P j T e hN hT w.1
    · have hclear : active → Clear K m Y w.seed := fun h => Clear.word (hx h)
      exact .word (hT.pend w.seed hclear) (tfg_gens P j T e hT w.shells) (hN.pend w hclear)
    · exact .word .leaf (tfg_gens P j T e hT z.shells) (hN.zero z)
  atom := fun x => by
    refine .note ?_
    rcases x with a | i
    · exact hT.atom a
    · exact .pinch (hT.ord i.1)

end Pass

theorem tf_step {Z : GState L} {P : Params} (g : GData Z)
    (hg : IsGated P g) (hr : active → Retired K m g) {next : Prop} (hn : active → next)
    {T : Trees Z} {e : CExP Z} (hT : TFInv K m active R T e) :
    TFInv K m next R (stepTrees g T) (e.step g) where
  ord := fun x => by
    refine .note ?_
    rcases x with i | q
    · exact .conj (hT.ord i)
    · exact .conj (hT.pend q.1 (fun h => (hr h).rel hg q))
  pend := fun q hq => .note (.conj (hT.pend q.1 (fun h => (hr h).stay hg q (hq (hn h)))))
  atom := fun x => by
    refine .note ?_
    rcases x with a | τ
    · exact hT.atom a.1
    · exact .leaf

theorem tf_start (Y0 : GState L) : TFInv K m active R (startTrees Y0) (CExP.start Y0) :=
  ⟨fun _ => .note .leaf, fun _ _ => .note .leaf, fun _ => .note .leaf⟩

end QATail.Seed
