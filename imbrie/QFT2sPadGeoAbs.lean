import imbrie.QRCSDGate
import imbrie.QRCSDShape
import imbrie.QRCSDStmt

/-! # QFT2sPadGeoAbs · the geometric step of the pad leaf, abstract form

Task `t2s-r2-padgeo` (Sonnet worker of the t2s lead). Log: `QF_T2S_PADGEO_log.md`. New file; nothing existing
is edited.

`padGeo_abs`: at ONE state `Z`, ONE key `e`, ONE birth `(B, S)` of side `s`, ONE non-table atom `i` assigned to `B`
whose booking is an interval of sites (`IsBooking`): from
* (g1) `clip B ⊆ clip S` and `S` meets `Q` (`S.lo ≤ hi e`, `lo e + 1 ≤ S.hi`),
* the witness sites `W ⊆ clip S`, `clip B ⊆ W`,
* the PadIn-conditional inclusion `phys book ⊆ DomSet W ∪ ExtSet`,
* (g4)/(g5) the cell coverage: every non-free site `x` of `Z` lies in the clip of an interval `d` that meets `Q`
  (`d.lo ≤ hi e`, `lo e + 1 ≤ d.hi`) and whose clip is inside `clip S` or disjoint from it
  (a stored cell of `Z` is the clip of a register cell, and `S` is a union of register cells),

the booking lies in `clip S ∪ freeDec Z e`.  Proof: the booking `I` is an interval through a site `b0` of `B`
(outward of the collar). A window site of `I` forces the pad site into `I` (so `DomSet` applies); a site outside
the window is free (`freeDec`) or lies in a stored cell `d` meeting `Q`: on the near side `d` contains `b0` or the
site is between `b0` and `Q` (inside `S`), on the far side `d` contains the far collar site, which is a window site
of `I` and so lies in `clip S`; then `d ⊆ clip S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
open scoped Classical

namespace QFT2sPadGeoAbs

open ImbrieModel PX.PW PX.RS QRCSD

variable {L : ℕ}

/-- A site of `Λ` with a prescribed integer value. -/
theorem exFin {n : ℤ} (h0 : 0 ≤ n) (h1 : n < L) : ∃ z : Fin L, (z.val : ℤ) = n :=
  ⟨⟨n.toNat, by omega⟩, by simp only; omega⟩

/-- An interval of sites contains every site between two of its sites. -/
theorem mem_between {I : Finset (Fin L)} (hI : PKOutputs.IsInterval I) {x y p : Fin L} (hx : x ∈ I) (hy : y ∈ I)
    (h1 : (x.val : ℤ) ≤ p.val) (h2 : (p.val : ℤ) ≤ y.val) : p ∈ I :=
  hI x y p hx hy (Fin.le_def.2 (by omega)) (Fin.le_def.2 (by omega))

/-- A non-table atom assigned to `B` has a site of `B` in its physical booking. -/
theorem asg_site {Z : GState L} {B : PP.Iv} {a : Z.st.aIdx} (ha : AsgAtom Z B a) (hnt : ¬ (Z.st.atom a).IsTable) :
    ∃ b : Fin L, b ∈ Z.st.part.phys (Z.st.atom a).book ∧ b ∈ clip L B := by
  unfold AsgAtom at ha
  revert ha
  cases hk : (Z.st.atom a).kind with
  | table K ρ => exact absurd ⟨K, ρ, hk⟩ hnt
  | bare src =>
    intro ha
    obtain ⟨c, hc, z, hz⟩ := ha
    exact ⟨z, Z.st.part.cell_subset_phys hc (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩
  | pos p x α I0 =>
    intro ha
    obtain ⟨c, hc, z, hz⟩ := ha
    exact ⟨z, Z.st.part.cell_subset_phys hc (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩

/-- **The geometric step, abstract form.** -/
theorem padGeo_abs {Z : GState L} {e : CD.Key} {s : Side} {B S : PP.Iv} {W : Finset (Fin L)}
    (i : Z.st.aIdx) (hpad : padBeyond s e B) (ha : AsgAtom Z B i) (hnt : ¬ (Z.st.atom i).IsTable)
    (hbk : Z.st.part.IsBooking (Z.st.atom i).book)
    (hBS : clip L B ⊆ clip L S) (hSQ : S.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ S.hi)
    (hW : W ⊆ clip L S) (hBW : clip L B ⊆ W) (hlh : CD.lo e + 1 ≤ CD.hi e)
    (hPad : PadIn s e Z (Z.st.atom i).book →
      Z.st.part.phys (Z.st.atom i).book ⊆ DomSet s e W ∪ ExtSet s e)
    (hcell : ∀ x : Fin L, ¬ FreeAt Z x → ∃ d : PP.Iv, x ∈ clip L d ∧ d.lo ≤ CD.hi e ∧ CD.lo e + 1 ≤ d.hi ∧
      (clip L d ⊆ clip L S ∨ Disjoint (clip L d) (clip L S))) :
    Z.st.part.phys (Z.st.atom i).book ⊆ clip L S ∪ QRCov.freeDec Z e := by
  obtain ⟨b0, hb0I, hb0B⟩ := asg_site ha hnt
  have hIv := Z.st.part.phys_interval hbk
  have hb0S : b0 ∈ clip L S := hBS hb0B
  have hb0S' := mem_clip.1 hb0S
  have hD : DomSet s e W ⊆ clip L S := domSet_sub hpad hW hb0B (hBW hb0B)
  -- the window sites of the booking lie in `clip S` once the pad site is in the booking
  have hwinS : ∀ z, z ∈ Z.st.part.phys (Z.st.atom i).book → PadIn s e Z (Z.st.atom i).book →
      InWin s e (z.val : ℤ) → z ∈ clip L S := by
    intro z hz hP hwz
    rcases Finset.mem_union.1 (hPad hP hz) with h | h
    · exact hD h
    · exact absurd hwz (Finset.mem_filter.1 h).2
  -- the pad site is in the booking as soon as it separates `b0` from a window site of the booking
  have hpadIn : ∀ z, z ∈ Z.st.part.phys (Z.st.atom i).book → InWin s e (z.val : ℤ) →
      PadIn s e Z (Z.st.atom i).book := by
    intro z hz hwz
    rw [inWin_iff] at hwz
    have hb := mem_clip.1 hb0B
    cases s
    · simp only [padBeyond] at hpad
      obtain ⟨p, hp⟩ := exFin (L := L) (n := CD.lo e - 1) (by have := b0.2; omega) (by have := z.2; omega)
      refine ⟨p, mem_between hIv hb0I hz (by omega) (by omega), ?_⟩
      simpa [padS] using hp
    · simp only [padBeyond] at hpad
      obtain ⟨p, hp⟩ := exFin (L := L) (n := CD.hi e + 2) (by have := z.2; omega) (by have := b0.2; omega)
      refine ⟨p, mem_between hIv hz hb0I (by omega) (by omega), ?_⟩
      simpa [padS] using hp
  intro z hz
  by_cases hwin : InWin s e (z.val : ℤ)
  · exact Finset.mem_union_left _ (hwinS z hz (hpadIn z hz hwin) hwin)
  by_cases hfr : FreeAt Z z
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hfr⟩)
    rw [inWin_iff] at hwin
    omega
  refine Finset.mem_union_left _ ?_
  obtain ⟨d, hzd, hd1, hd2, hdis⟩ := hcell z hfr
  have hzd' := mem_clip.1 hzd
  rw [inWin_iff] at hwin
  have hb := mem_clip.1 hb0B
  -- from a common site of `clip d` and `clip S`, the site lies in `clip S`
  have key : ∀ w : Fin L, w ∈ clip L d → w ∈ clip L S → z ∈ clip L S := by
    intro w hwd hwS
    rcases hdis with h | h
    · exact h hzd
    · exact absurd hwS (fun hh => (Finset.disjoint_left.1 h hwd) hh)
  cases s
  · simp only [padBeyond] at hpad
    by_cases hnear : (z.val : ℤ) < CD.lo e
    · by_cases hzb : (b0.val : ℤ) ≤ z.val
      · rw [mem_clip]; constructor <;> omega
      · exact key b0 (mem_clip.2 ⟨by omega, by omega⟩) hb0S
    · -- far side: the far collar site `hi e + 1` is a window site of the booking
      have hfar : CD.hi e + 1 < (z.val : ℤ) := by omega
      have hP : PadIn .L e Z (Z.st.atom i).book := by
        obtain ⟨p, hp⟩ := exFin (L := L) (n := CD.lo e - 1) (by have := b0.2; omega) (by have := z.2; omega)
        refine ⟨p, mem_between hIv hb0I hz (by omega) (by omega), ?_⟩
        simpa [padS] using hp
      obtain ⟨f, hf⟩ := exFin (L := L) (n := CD.hi e + 1) (by omega) (by have := z.2; omega)
      have hfI : f ∈ Z.st.part.phys (Z.st.atom i).book := mem_between hIv hb0I hz (by omega) (by omega)
      have hfS : f ∈ clip L S := hwinS f hfI hP ((inWin_iff _ _ _).2 ⟨by omega, by omega⟩)
      exact key f (mem_clip.2 ⟨by omega, by omega⟩) hfS
  · simp only [padBeyond] at hpad
    by_cases hnear : CD.hi e + 1 < (z.val : ℤ)
    · by_cases hzb : (z.val : ℤ) ≤ b0.val
      · rw [mem_clip]; constructor <;> omega
      · exact key b0 (mem_clip.2 ⟨by omega, by omega⟩) hb0S
    · have hfar : (z.val : ℤ) < CD.lo e := by omega
      have hP : PadIn .R e Z (Z.st.atom i).book := by
        obtain ⟨p, hp⟩ := exFin (L := L) (n := CD.hi e + 2) (by have := z.2; omega) (by have := b0.2; omega)
        refine ⟨p, mem_between hIv hz hb0I (by omega) (by omega), ?_⟩
        simpa [padS] using hp
      obtain ⟨f, hf⟩ := exFin (L := L) (n := CD.lo e) (by omega) (by have := b0.2; omega)
      have hfI : f ∈ Z.st.part.phys (Z.st.atom i).book := mem_between hIv hz hb0I (by omega) (by omega)
      have hfS : f ∈ clip L S := hwinS f hfI hP ((inWin_iff _ _ _).2 ⟨by omega, by omega⟩)
      exact key f (mem_clip.2 ⟨by omega, by omega⟩) hfS

end QFT2sPadGeoAbs
