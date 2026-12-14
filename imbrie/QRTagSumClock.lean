import imbrie.QRClsKP
import imbrie.QRL6D
import imbrie.QRL6F
import imbrie.QPClsWin
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCCertYC

/-! # QRTagSumClock · strict chronology (PDF Lemma 2.2)

Log: `QR_TAGSUM_log.md`. New file; nothing existing edited.

A tagged row `x` of a term `τ ∈ ltYCx` whose node is not the outer tag has `x.2.t < j`
(`row_clock_lt`; the `≤ j` form is `QRM12ZC.row_clock_le`). A core owner of a retained row therefore has
`b.k + 2 ≤ j` (`core_clock_le`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRTagSum

open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXT
open PX.FH QPBXTC CLEx QPBXTCCertYC QPClsWin

/-- An entry of the positioned rows of a shell node is the node's own row or lies in a child, whose clock is
strictly smaller. -/
theorem shell_entry {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) (σ : SInfo L) (c : ℝ)
    (κ0 : Config L → Config L → ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (n : ℕ)
    (nums : Fin n → NumD L) (S : Fin n → Finset (Fin L)) (z z' : Fin n → Config L) (as : Fin n → CLEx L)
    (b : ℕ) (hl : QRL6D.LOk b (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as)) (p : List ℕ)
    (e : List ℕ × SInfo L × KRow)
    (he : e ∈ QRL6.tagP plusAt val (.shell σ c κ0 S0 z0 z0' a0 n nums S z z' as) p) :
    e.2.1 = σ ∨ e.2.1.clock < σ.clock := by
  simp only [QRL6D.LOk] at hl
  simp only [QRL6.tagP, List.mem_append, List.mem_flatten, List.mem_ofFn, List.mem_map] at he
  rcases he with (he | ⟨h, -, rfl⟩) | ⟨l, ⟨k, rfl⟩, he⟩
  · exact Or.inr (QRL6D.tagP_A _ _ a0 _ hl.2.2.1 _ e he).1
  · exact Or.inl rfl
  · exact Or.inr (QRL6D.tagP_A _ _ (as k) _ (hl.2.2.2 k) _ e he).1

variable {F : RuleFam} {γ : ℝ} {cut : QPBXTCStop.CutFam F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
  {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}

/-- **Strict chronology of a tagged row** (PDF Lemma 2.2, first half): a tagged row of a term of `ltYCx`
whose node is not the outer tag has clock `< j`. -/
theorem row_clock_lt (hτ : τ ∈ QPBXTCStop.ltYCx F γ cut L ω j i t) {x : SInfo L × KRow}
    (hx : x ∈ tagF (F := F) (γ := γ) ω τ) (hne : rootInfo τ ≠ some x.1) : x.2.t < j := by
  have hx' : x ∈ tagged (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ) := hx
  rw [← QRL6F.pfTagP_map_snd _ _ τ []] at hx'
  obtain ⟨e, he, hex⟩ := List.mem_map.mp hx'
  have hinv : QRL6D.Inv j (texCAt F γ ω L j) := QRL6D.inv_texCW _ _ _ _ _ _ j
  have hok : QRL6D.Ok (j + 1) (texShellAtC F γ ω L j i t) := QRL6D.ok_rootC _ _ hinv 1 i t
  have hl := QRL6D.lok_labelings (stdPlanC (cut L ω j i t)) _ _ hok τ hτ
  have h2 := QRL6F.pfTagP_clock _ _ τ [] e he
  have hxe1 : e.2.1 = x.1 := congrArg Prod.fst hex
  have hxe2 : e.2.2 = x.2 := congrArg Prod.snd hex
  rw [hxe2] at h2
  obtain ⟨S0, z0, z0', a0, S, z, z', as, rfl, -, -⟩ := labelingsC_shell hτ
  rcases shell_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl [] e he with h1 | h1
  · exfalso
    apply hne
    simp only [rootInfo]
    rw [← hxe1, h1]
  · have := hl.1
    omega

/-- **A core owner of a retained row has `b.k + 2 ≤ j`** (PDF Lemma 2.2, second half; the core clause of
`OwnOK` is `b.k < r.t`). -/
theorem core_clock_le (hτ : τ ∈ QPBXTCStop.ltYCx F γ cut L ω j i t) {x : SInfo L × KRow}
    (hx : x ∈ tagF (F := F) (γ := γ) ω τ) (hne : rootInfo τ ≠ some x.1) {b : PX.FH.BirthRec}
    (hbk : b.k < x.2.t) : b.k + 2 ≤ j := by
  have := row_clock_lt hτ hx hne
  omega

end QRTagSum
