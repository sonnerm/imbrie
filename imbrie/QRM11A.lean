import imbrie.QRM11N
import imbrie.QPBXTermsCRec
import imbrie.QPBXR1
import imbrie.QPBXTCStopRule
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCert
import imbrie.QPT2CatCode
import imbrie.QPBXTerms
import imbrie.QPBXTermsC

/-! # QRM11A · `ActInLam` at the actual records

The rows of an actual record `recC F γ L ω j i pv keep τ` are (a sublist, up to permutation, of) the
`keptRowsOf (toL τ)` (`hRecRowsCC`, proved), whose labels are `dset`s: sets of sites `((s : Fin L) : ℕ)`
cut to a window. Hence `act h ⊆ [0, L)`. No boundary configuration occurs. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cover

namespace QRM11A
open QPBXTCCertP QPBXTCCert QPT2Cat QPBXT QPBXTC QPBXTCStop QPBXR1 CLEx

theorem al_mem_dset {L : ℕ} (u plus : Config L) (I : PP.Iv) {x : ℤ} (hx : x ∈ dset u plus I) :
    0 ≤ x ∧ x < (L : ℤ) := by
  simp [dset] at hx
  obtain ⟨⟨s, -, rfl⟩, -⟩ := hx
  have := s.2
  omega

theorem al_act_krows {L : ℕ} {σ : SInfo L} {plusAt : ℕ → Config L} {z z' : Config L} {h : KRow}
    (hh : h ∈ krows σ plusAt z z') : ∀ x ∈ act h, 0 ≤ x ∧ x < (L : ℤ) := by
  intro x hx
  simp only [krows, List.mem_map] at hh
  obtain ⟨I, -, rfl⟩ := hh
  simp only [act, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx
  rcases hx.1 with h1 | h1
  · exact al_mem_dset _ _ _ h1.1
  · exact al_mem_dset _ _ _ h1.1

theorem al_shellRows {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ : LEx L, ∀ p ∈ shellRows plusAt val τ, ∀ h ∈ p.2, ∀ x ∈ act h, 0 ≤ x ∧ x < (L : ℤ)
  | .opq _, p, hp => by simp [shellRows] at hp
  | .un k S z z' a, p, hp => by
      simp only [shellRows, List.mem_append] at hp
      rcases hp with hp | hp
      · exact al_shellRows plusAt val a p hp
      · cases k with
        | shell σ c κ n cs =>
            simp only [List.mem_singleton] at hp
            subst hp
            intro h hh
            exact al_act_krows (mtrans_sub val _ h hh)
        | _ => simp at hp
  | .word c S0 z0 z0' a0 m S z z' as, p, hp => by
      simp only [shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn] at hp
      rcases hp with hp | ⟨l, ⟨k, rfl⟩, hp⟩
      · exact al_shellRows plusAt val a0 p hp
      · exact al_shellRows plusAt val (as k) p hp

theorem al_keptRowsOf {L : ℕ} (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (τ : LEx L) :
    ∀ h ∈ keptRowsOf plusAt val keep τ, ∀ x ∈ act h, 0 ≤ x ∧ x < (L : ℤ) := by
  intro h hh
  obtain ⟨p, hp1, hp2⟩ := List.mem_flatMap.mp hh
  exact al_shellRows plusAt val τ p hp1 h (List.mem_of_mem_filter hp2)

/-- **`ActInLam` at the class of an actual record**: any cut family, any pivot rule, any selection, any
term of `ltYCx`. (Rows of the class are the kept rows of the code; no capped-shell or nonvanishing
hypothesis is needed.) -/
theorem actInLam_recC (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx)
    (pv : PX.FH.BirthRec → Bool) (keep : SInfo L → Bool) (τ : CLEx L)
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) :
    QRM11N.ActInLam L (recC F γ L ω j i pv keep τ) := by
  intro h hh x hx
  have hp := hRecRowsCC F γ L ω j i t (cut L ω j i t) (fun σ _ => keep σ)
    (QPBXY.pivOf F γ L ω j i pv) τ hτ
  exact al_keptRowsOf _ _ _ (toL τ) h (hp.subset hh) x hx

/-- **`ActInLam` for every actual record of a surviving term of a capped shell** (the class quantifier of
`AllRec`). -/
theorem allRec_actInLam (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) :
    AllRec F γ cut (fun L _ _ c => QRM11N.ActInLam L c) := by
  intro L ω j i t _ pv τ hτ _ keep
  exact actInLam_recC F γ cut L ω j i t pv keep τ hτ

end QRM11A
