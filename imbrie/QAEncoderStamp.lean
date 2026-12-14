import imbrie.QR3QWTracePos
import imbrie.QR3PPly
import imbrie.QPT2Cover
import imbrie.QPBXMEx
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXEncF
import imbrie.QPBXEncG
import imbrie.QPBXTCLinkCore
import imbrie.QUBxTree

/-!
# Creation notes in slotted rotation operands

A slotted rotation cannot have descended from a carried opaque record alone.
The creation note remains visible across weak passes and strong steps. Its
extent is an interval at creation. Its key identifies the tree vertex when
the operand is matched to the tree.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset MBL ImbrieModel PX PX.PW PX.RP QPT2Cover
open QPBXM QPBXT QPBXTC QPBXEncF QPBXEncG QPBXTCLink
open QPCodex.CellRule QR3P QUBxTree

namespace QAEncoder
variable {L : ℕ}

def isWord : LEx L → Prop
  | .word .. => True
  | _ => False

/-- A creation note on the initial chain of carries, above the first word. -/
def Mark (m : Note L) : LEx L → Prop
  | .un (.note d) _ _ _ a => (d = m ∧ isWord a) ∨ Mark m a
  | .un (.conj _) _ _ _ a => Mark m a
  | _ => False

private theorem word_match {y : AT} {e : CEx L} {τ : CLEx L} {cut : Note L → Bool}
    (ht : TM y e) (hτ : τ ∈ labelingsC (stdPlanC cut) e) (hw : isWord τ.toL) : IsWordC e := by
  cases ht with
  | word => trivial
  | start | table | res => obtain rfl := List.mem_singleton.mp hτ; cases hw
  | pinch | offd | crowd | conj => obtain ⟨_, _, _, _, rfl⟩ := QPBXLabInj.mem_unItems hτ; cases hw
  | @note _ d _ _ _ _ _ =>
    cases hc : cut d <;> simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ↓reduceIte] at hτ
    · obtain ⟨_, _, _, _, rfl⟩ := QPBXLabInj.mem_unItems hτ; cases hw
    · obtain rfl := List.mem_singleton.mp hτ; cases hw

/-- The creation note actually found on the labelled operand, and not a
later carry note, supplies the key. -/
theorem mark_key {m : Note L} {cut : Note L → Bool} :
    ∀ {y : AT} {e : CEx L} {τ : CLEx L}, TM y e → τ ∈ labelingsC (stdPlanC cut) e →
      Mark m τ.toL → QPBXY.atKey y = some (QPBXY.noteKey m)
  | _, _, _, .note (m := d) _ ht hk _, hτ, hm => by
    cases hc : cut d <;> simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ↓reduceIte] at hτ
    · obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
      change (d = m ∧ isWord a.toL) ∨ Mark m a.toL at hm
      rcases hm with ⟨rfl, hw⟩ | h
      · exact hk (word_match ht ha hw)
      · exact mark_key ht ha h
    · obtain rfl := List.mem_singleton.mp hτ; cases hm
  | _, _, _, .conj ht, hτ, hm => by
    obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
    exact mark_key ht ha hm
  | _, _, _, .pinch .., hτ, hm
  | _, _, _, .offd .., hτ, hm
  | _, _, _, .crowd .., hτ, hm => by
    obtain ⟨_, _, _, _, rfl⟩ := QPBXLabInj.mem_unItems hτ; cases hm
  | _, _, _, .start, hτ, hm
  | _, _, _, .table, hτ, hm
  | _, _, _, .res, hτ, hm => by obtain rfl := List.mem_singleton.mp hτ; cases hm
  | _, _, _, .word .., hτ, hm => by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ; cases hm

private def StampedRecord (e : CEx L) : Prop :=
  ∀ cut τ, τ ∈ labelingsC (stdPlanC cut) e → usubF τ.toL ≠ ∅ →
    ∃ m, Mark m τ.toL ∧ cut m = false ∧ PKOutputs.IsInterval m.ext

private theorem carry_note (d : Note L) {e : CEx L} (he : StampedRecord e) :
    StampedRecord (.note d e) := by
  intro cut τ hτ hs
  cases hc : cut d <;> simp only [labelingsC, stdPlanC, hc, Bool.false_eq_true, ↓reduceIte] at hτ
  · obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
    have hs' : usubF a.toL ≠ ∅ := by
      simpa only [CLEx.toL, stdPlanC, usubF, QPBXBitsGeo.img_empty, empty_union] using hs
    obtain ⟨m, hm, hn, hi⟩ := he cut a ha hs'
    exact ⟨m, Or.inr hm, hn, hi⟩
  · obtain rfl := List.mem_singleton.mp hτ; exact (hs rfl).elim

private theorem carry_conj (V : Op L) {e : CEx L} (he : StampedRecord e) :
    StampedRecord (.conj V e) := by
  intro cut τ hτ hs
  obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
  exact he cut a ha (by
    simpa only [CLEx.toL, stdPlanC, usubF, QPBXBitsGeo.img_empty, empty_union] using hs)

private theorem word_stamp (d : Note L) (hi : PKOutputs.IsInterval d.ext) {c s n sh} :
    StampedRecord (.note d (.word c s n sh)) := by
  intro cut τ hτ hs
  rw [labelingsC] at hτ
  split at hτ
  · obtain rfl := List.mem_singleton.mp hτ; exact (hs rfl).elim
  · rename_i hc
    obtain ⟨_, _, a, ha, rfl⟩ := QPBXLabInj.mem_unItems hτ
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := QPBXLabInj.mem_labelingsC_word ha
    exact ⟨d, Or.inl ⟨rfl, trivial⟩, Bool.eq_false_iff.mpr hc, hi⟩

private structure Records {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, StampedRecord (e.ord i)
  pend : ∀ a, StampedRecord (e.pend a)

private theorem pass_records {Y : GState L} {e : CExP Y} (P : Params) (k : ℕ)
    (hb : J2 (gpassZ P Y).st) (h : Records e) : Records (e.pass P k) where
  ord := by
    intro x
    have hi : PKOutputs.IsInterval (ordNote (gpassZ P Y) x).ext :=
      (gpassZ P Y).st.part.phys_interval (hb.ord x).2.2
    rcases x with i | w
    · exact carry_note _ (h.ord i.1)
    · exact word_stamp _ hi
  pend := by
    intro x
    have hi : PKOutputs.IsInterval (pendNote (gpassZ P Y) x).ext :=
      (gpassZ P Y).st.part.phys_interval (hb.pend x).2.2.2
    rcases x with ((q | i | w | w) | z)
    · exact carry_note _ (h.pend q)
    · apply carry_note
      intro _ τ hτ hs
      obtain rfl := List.mem_singleton.mp hτ; exact (hs rfl).elim
    · exact word_stamp _ hi
    · exact word_stamp _ hi
    · exact word_stamp _ hi

private theorem step_records {Z : GState L} {e : CExP Z} (g : GData Z)
    (h : Records e) : Records (e.step g) where
  ord := by
    rintro (i | q)
    · exact carry_note _ (carry_conj _ (h.ord i))
    · exact carry_note _ (carry_conj _ (h.pend q.1))
  pend q := carry_note _ (carry_conj _ (h.pend q.1))

variable {F : QPRun.RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts} {ω : Disorder}

private theorem run_records (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) : ∀ k, Records (texCAt F γ ω L k)
  | 0 => by
    constructor <;> intro x <;> apply carry_note <;> intro _ τ hτ hs <;>
      obtain rfl := List.mem_singleton.mp hτ <;> exact (hs rfl).elim
  | k+1 => step_records _ (pass_records _ k (QPCI.passZ_interWF h hω L k).j2 (run_records h hω k))

/-- Every slotted rotation at an actual encoder position has an uncut
creation note, including rotations over pending records. -/
theorem creation_note (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hω : AJGood.UnitBox ω) {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {cut : Note L → Bool} {τ : CLEx L}
    (hτ : τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t))
    {p : List ℕ} {V : Op L} {S : Finset (Fin L)} {z z' : Config L} {a : LEx L}
    (hp : atP τ.toL p = some (.un (.conj V) S z z' a))
    (hs : locAt ∅ τ.toL p ≠ ∅) :
    ∃ m, Mark m a ∧ cut m = false ∧ PKOutputs.IsInterval m.ext := by
  have valid (s : ℕ) :=
    pass_records _ s (QPCI.passZ_interWF h hω L s).j2 (run_records (L := L) h hω s)
  have hr := QPCodex.allAt_texShellAtC F γ ω L (fun _ => StampedRecord)
    (fun s i => (valid s).ord i) (fun s q _ => (valid s).pend q) j i t
  obtain ⟨_, _, b, _, hb, hlabel, rfl, rfl⟩ :=
    operand_at_rotation cut (fun _ => StampedRecord) _ _ hr τ hτ p V S z z' a hp
  apply hb cut b hlabel
  simpa only [locAt_of hp, ply_loc_empty, usubF, QPBXBitsGeo.img_empty, empty_union] using hs

end QAEncoder
