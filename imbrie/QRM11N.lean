import imbrie.QPBXTCCertP
import imbrie.QPRun
import imbrie.QPBXTCCert
import imbrie.QPT2CatCode

/-! # QRM11N · item N1: the nonempty clause `(clip L b.B).Nonempty` of `SliceGlobR`

`CoreOwnAtP G P v b` records `b ∈ c.piv`, `b.k < t`, `∃ x ∈ act row, InQ b x`, `G.safe`, and the own block.
None of these ties a site to the volume: `T2Class` is volume-free (rows `act h ⊆ ℤ`, `b.B : Iv` are integer data,
`bbox` is cut to `Λ` but `B ⊆ bbox` is not a field of `BirthRec`), and `AdmP`/`Plan` constrain only the pivot
structure of `crd (QuC e)`. So the clause is NOT derivable from `CoreOwnAtP`/`AdmP` alone; it is a fact about
ACTUAL records (`recC F γ L ω j i pv keep τ`, where the run is on `Λ = [0, L)`).

Frozen input (FROZEN, not proved), the volume-containment of the active sites of the kept rows:
`ActInLam L c`. It holds for the class of an actual record (rows are read in the run on `Λ`); not verified in
Lean. From it, N1 holds at every safe core own block, for every admissible plan, generic in `T F γ G C dstar e n`.
`n1_of_piv` is the weaker equivalent form for the pivot births alone. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QRM11N
open QPBXTCCertP QPBXTCCert QPT2Cat

/-- **FROZEN input.** The active sites of the kept rows of the class lie in `Λ = [0, L)`. -/
def ActInLam (L : ℕ) (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ x ∈ act h, 0 ≤ x ∧ x < (L : ℤ)

/-- **FROZEN input (weaker form).** Every recorded pivot birth has `B ∩ Λ ≠ ∅`. -/
def PivBInLam (L : ℕ) (c : T2Class) : Prop :=
  ∀ b ∈ c.piv, (clip L b.B).Nonempty

theorem n1_of_piv {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} (hI : PivBInLam L c)
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (hb : CoreOwnAtP G P v b) : (clip L b.B).Nonempty :=
  hI b hb.1

theorem n1_pivBInLam_of_act {L : ℕ} {c : T2Class} (hA : ActInLam L c)
    {T : T2Par} {F : RuleFam} {γ : ℝ} {e : CD.Key} {n : ℕ}
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (b : PX.FH.BirthRec)
    (hb : CoreOwnAtP G P v b) : (clip L b.B).Nonempty := by
  obtain ⟨-, -, ⟨s, hs, hB⟩, -⟩ := hb
  have hmem : c.rows.get v ∈ c.rows := List.get_mem _ _
  obtain ⟨h0, hL⟩ := hA _ hmem s hs
  refine ⟨⟨s.toNat, by omega⟩, ?_⟩
  rw [mem_clip]
  obtain ⟨h1, h2⟩ := hB
  simp only
  omega

/-- **N1.** The nonempty clause of `SliceGlobR` (and of `SliceHomR`), for every admissible plan, row and safe
core own block, given the volume containment of the active sites of the kept rows. -/
theorem n1_nonempty {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
    {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} (hA : ActInLam L c) :
    ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
      CoreOwnAtP G P v b → (clip L b.B).Nonempty :=
  fun P _ v b hb => n1_pivBInLam_of_act hA P v b hb

end QRM11N
