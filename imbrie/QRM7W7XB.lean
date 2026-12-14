import imbrie.QPBXTCLinkF3
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC
import imbrie.QPBXTCLinkRun

/-! # QRM7W7XB · the colleague-shape invariant with creation notes and shell clocks

New file. `W7xCS b e`: shells only as colleagues, every shell's principal is `offd (note m body)` with
`m.grade = σ.grade`, `σ.clock < b`, and `note m body` a chain of notes and conjugations ending in a creation
note over a word or in an opaque leaf (`W7xWSa`). `w7x_cs_rootE`: it holds for `rootE` at the bound `j`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cover QPBXT QPBXTC

namespace QRM7

open QPBXTCLink

variable {L : ℕ}

/-- A chain of notes and conjugations ending in a creation note over a word, or in an opaque leaf. -/
inductive W7xWSa : CEx L → Prop
  | tex {e : TEx L} : W7xWSa (.tex e)
  | leaf {k : LeafKind} {X : Op L} : W7xWSa (.leaf k X)
  | res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} : W7xWSa (.res lg e n sh D)
  | cw {m : Note L} {cf : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} :
      W7xWSa (.note m (.word cf s n sh))
  | note {m : Note L} {e : CEx L} : W7xWSa e → W7xWSa (.note m e)
  | conj {T : Op L} {e : CEx L} : W7xWSa e → W7xWSa (.conj T e)

mutual
inductive W7xCS : ℕ → CEx L → Prop
  | tex {b : ℕ} {e : TEx L} : W7xCS b (.tex e)
  | leaf {b : ℕ} {k : LeafKind} {X : Op L} : W7xCS b (.leaf k X)
  | res {b : ℕ} {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} : W7xCS b (.res lg e n sh D)
  | pinch {b : ℕ} {e : CEx L} : W7xCS b e → W7xCS b (.pinch e)
  | offd {b : ℕ} {e : CEx L} : W7xCS b e → W7xCS b (.offd e)
  | conj {b : ℕ} {T : Op L} {e : CEx L} : W7xCS b e → W7xCS b (.conj T e)
  | note {b : ℕ} {m : Note L} {e : CEx L} : W7xCS b e → W7xCS b (.note m e)
  | word {b : ℕ} {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} :
      W7xCS b s → (∀ k, W7xCSh b (sh k)) → W7xCS b (.word c s n sh)
inductive W7xCSh : ℕ → CEx L → Prop
  | shell {b : ℕ} {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {m : Note L} {bd : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} :
      m.grade = σ.grade → σ.clock < b → W7xWSa (.note m bd) → W7xCS b bd → (∀ k, W7xCS b (cs k)) →
        W7xCSh b (.shell σ c κ0 (.offd (.note m bd)) n nums cs)
end

theorem w7x_cs_mono {b b' : ℕ} (hb : b ≤ b') {e : CEx L} (h : W7xCS b e) : W7xCS b' e :=
  @W7xCS.rec L b (fun e _ => W7xCS b' e) (fun e _ => W7xCSh b' e)
    W7xCS.tex W7xCS.leaf W7xCS.res
    (fun _ ih => W7xCS.pinch ih) (fun _ ih => W7xCS.offd ih)
    (fun _ ih => W7xCS.conj ih) (fun _ ih => W7xCS.note ih)
    (fun _ _ ih ih2 => W7xCS.word ih fun k => ih2 k)
    (fun hm hc hw _ _ ih ih2 => W7xCSh.shell hm (lt_of_lt_of_le hc hb) hw ih fun k => ih2 k)
    e h

structure W7xInv (b : ℕ) {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, W7xCS b (e.ord i) ∧ W7xWSa (e.ord i)
  pend : ∀ q, W7xCS b (e.pend q) ∧ W7xWSa (e.pend q)
  atom : ∀ a, W7xCS b (e.atom a)

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem w7x_cshExC (h : W7xInv j e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : W7xCSh (j + 1) (cshExC P j e c i t) := by
  obtain ⟨b, hb⟩ := hon i
  have hi := h.ord i
  have hws := hi.2
  have hcs := hi.1
  unfold cshExC
  rw [hb] at hcs hws ⊢
  cases hcs with
  | note hb' =>
    exact W7xCSh.shell rfl (Nat.lt_succ_self _) hws (w7x_cs_mono (Nat.le_succ _) hb')
      fun _ => w7x_cs_mono (Nat.le_succ _) (h.atom _)

theorem w7x_cseedEx (h : W7xInv j e) (s : Weak.Seed P Y.st) : W7xCS (j + 1) (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  have hm := fun x => w7x_cs_mono (Nat.le_succ j) (h.ord x).1
  cases κ
  · exact hm i
  · exact W7xCS.pinch (hm i)
  · exact W7xCS.offd (hm i)
  · unfold cseedEx cresEx; exact W7xCS.res
  · exact hm i

theorem w7x_cwordEx (h : W7xInv j e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (w : Weak.Word P Y.st) : W7xCS (j + 1) (cwordEx P j e w) :=
  W7xCS.word (w7x_cseedEx P j h _) fun _ => w7x_cshExC P j h hon _ _ _

theorem w7x_inv_pass (h : W7xInv j e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b) :
    W7xInv (j + 1) (e.pass P j) where
  ord := fun x => by
    refine ⟨?_, ?_⟩
    · show W7xCS (j + 1) (CEx.note _ (cexPassOrd P j e x))
      refine W7xCS.note ?_
      rcases x with i | w
      · exact w7x_cs_mono (Nat.le_succ j) (h.ord i.1).1
      · exact w7x_cwordEx P j h hon _
    · show W7xWSa (CEx.note _ (cexPassOrd P j e x))
      rcases x with i | w
      · exact W7xWSa.note (h.ord i.1).2
      · exact W7xWSa.cw
  pend := fun x => by
    refine ⟨?_, ?_⟩
    · show W7xCS (j + 1) (CEx.note _ (cexPassPend P j e x))
      refine W7xCS.note ?_
      rcases x with ((q | i | w | w) | z)
      · exact w7x_cs_mono (Nat.le_succ j) (h.pend q).1
      · unfold cexPassPend cresEx; exact W7xCS.res
      · exact w7x_cwordEx P j h hon _
      · exact W7xCS.word (w7x_cs_mono (Nat.le_succ j) (h.pend _).1)
          fun _ => w7x_cshExC P j h hon _ _ _
      · exact W7xCS.word (by unfold cresEx; exact W7xCS.res) fun _ => w7x_cshExC P j h hon _ _ _
    · show W7xWSa (CEx.note _ (cexPassPend P j e x))
      rcases x with ((q | i | w | w) | z)
      · exact W7xWSa.note (h.pend q).2
      · unfold cexPassPend cresEx; exact W7xWSa.note W7xWSa.res
      · exact W7xWSa.cw
      · exact W7xWSa.cw
      · exact W7xWSa.cw
  atom := fun x => by
    show W7xCS (j + 1) (CEx.note _ (cexPassAtom P e x))
    refine W7xCS.note ?_
    rcases x with a | i
    · exact w7x_cs_mono (Nat.le_succ j) (h.atom a)
    · exact W7xCS.pinch (w7x_cs_mono (Nat.le_succ j) (h.ord i.1).1)

end Pass

theorem w7x_inv_step {b : ℕ} {Z : GState L} {e : CExP Z} (g : GData Z) (h : W7xInv b e) :
    W7xInv b (e.step g) where
  ord := fun x => by
    refine ⟨?_, ?_⟩
    · show W7xCS b (CEx.note _ (cexStepOrd e g x))
      refine W7xCS.note ?_
      rcases x with i | q
      · exact W7xCS.conj (h.ord i).1
      · exact W7xCS.conj (h.pend q.1).1
    · show W7xWSa (CEx.note _ (cexStepOrd e g x))
      rcases x with i | q
      · exact W7xWSa.note (W7xWSa.conj (h.ord i).2)
      · exact W7xWSa.note (W7xWSa.conj (h.pend q.1).2)
  pend := fun q => ⟨W7xCS.note (W7xCS.conj (h.pend q.1).1), W7xWSa.note (W7xWSa.conj (h.pend q.1).2)⟩
  atom := fun x => by
    show W7xCS b (CEx.note _ (cexStepAtom e g x))
    refine W7xCS.note ?_
    rcases x with a | τ
    · exact h.atom a.1
    · exact W7xCS.leaf

theorem w7x_inv_start (Y : GState L) : W7xInv 0 (CExP.start Y) :=
  ⟨fun _ => ⟨W7xCS.note W7xCS.leaf, W7xWSa.note W7xWSa.leaf⟩,
   fun _ => ⟨W7xCS.note W7xCS.leaf, W7xWSa.note W7xWSa.leaf⟩, fun _ => W7xCS.note W7xCS.leaf⟩

theorem w7x_inv_texCW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) :
    ∀ j : ℕ, W7xInv j (texCW P par D gate Y0 R0 j)
  | 0 => w7x_inv_start Y0
  | j + 1 => w7x_inv_step _ (w7x_inv_pass P j (w7x_inv_texCW P par D gate Y0 R0 j)
      (onote_run P par D gate Y0 R0 j))

theorem w7x_cs_rootE (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    W7xCS j (QPBXTCLink.rootE F γ L ω j i) ∧ W7xWSa (QPBXTCLink.rootE F γ L ω j i) :=
  (w7x_inv_texCW _ _ _ _ _ _ j).ord i

end QRM7
