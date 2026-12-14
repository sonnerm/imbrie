import imbrie.I1UGate
import imbrie.I1Geom
import imbrie.I1WRun
import imbrie.I1OpRun
import imbrie.I1OpStep
import imbrie.I1FTens

/-!
# I1UBirth: register, interval-clipping, booking, and frame-locality lemmas for births of `𝔚`

Source: `formal_run.md` (FR) Definitions 2.1–2.4 ((A1)–(A5)), `i1_structure.md` (IS) 4.1 ((G1)–(G4)),
4.2 (Lemma SUP); the geometry of an admissible history `I1Geom.Adm`. Log: `I1U_log.md` §3.

* `wRun_clock`, **`wRun_F`**: the register of `𝔚` at clock `j` is the formal register
  `I1Geom.fReg W.par H j` (start at PX clock `1` with no cell and no core, history sorted).
* `meets_of_clip`, `disjoint_clip`, `meets_mono`, `guard_sub_of_meets`: interval-clipping and guard
  inclusion against `Λ`.
* `asgAtom_iff`, `disjoint_phys`, `mem_clip_ivOf`, `sub_snap`, `asgSites_sub_guard`: booking
  characterisations and guard inclusion of assigned sites.
* `phys_loc`: a record supported on `X` in the working frame, with a frame splitting over `X`, is
  supported on `X` in physical values.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace I1UBirth

open MBL I1FTens I1UGate
open ImbrieModel PX PX.PW PX.RS I1WRun I1OpRun I1OpStep

variable {L : ℕ}

/-! ## The register of `𝔚` -/

theorem wRun_clock (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) (j : ℕ) : (wRun W D ω o Y0 F0 H j).Y.st.k = Y0.st.k + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show (wPass W (wRun W D ω o Y0 F0 H j)).st.k + 1 = Y0.st.k + (j + 1)
    rw [show (wPass W (wRun W D ω o Y0 F0 H j)).st.k = (wRun W D ω o Y0 F0 H j).Y.st.k from rfl,
      ih]
    omega

/-- **The register of `𝔚` is the formal register of the history** (start at PX clock `1` with no
stored cell and no core; every admissible history is sorted by clock). -/
theorem wRun_F (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (hk : Y0.st.k = 1) (hF : cc F0 = I1Geom.reg0) {H : I1Hist.Hist}
    (hs : H.Pairwise (fun β β' => β.k ≤ β'.k)) :
    ∀ j, (wRun W D ω o Y0 F0 H j).F = I1Geom.fReg W.par H j := by
  intro j
  induction j with
  | zero =>
    show cc F0 = (H.filter (fun β => decide (β.k < 0))).foldl (I1Geom.commitRec W.par) I1Geom.reg0
    have e : H.filter (fun β => decide (β.k < 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro β _
      simp
    simp only [hF, e, List.foldl_nil]
  | succ j ih =>
    show cc (commitBs (cfg W.par (wRun W D ω o Y0 F0 H j).Y.st.k)
      (wRun W D ω o Y0 F0 H j).F (birthsAt H j)) = I1Geom.fReg W.par H (j + 1)
    have hc : cfg W.par (1 + j) = W.par.cfg j :=
      (congrArg (cfg W.par) (Nat.add_comm 1 j)).trans (cfg_succ W.par j)
    rw [wRun_clock, hk, ih, hc, commitBs_birthsAt]
    have hf : I1Geom.fReg W.par H (j + 1) = (H.filter (fun β => decide (β.k = j))).foldl
        (I1Geom.commitRec W.par) (I1Geom.fReg W.par H j) := by
      unfold I1Geom.fReg
      rw [filter_lt_succ hs j, List.foldl_append]
    rw [hf]
    apply cc_of
    · exact I1Hist.fReg_waiting' W.par _ _ (I1Hist.fReg_waiting W.par H j)
    · exact I1Hist.fold_origins W.par _ _ (I1Hist.fReg_origins W.par H j)

/-! ## Intervals of `ℤ` against `Λ` -/

theorem meets_of_clip {I J : PP.Iv} (h : ¬ Disjoint (clip L I) (clip L J)) : I.Meets J := by
  obtain ⟨i, hiI, hiJ⟩ := Finset.not_disjoint_iff.mp h
  rw [mem_clip] at hiI hiJ
  exact ⟨by omega, by omega⟩

theorem disjoint_clip {I J : PP.Iv} (h : ¬ I.Meets J) : Disjoint (clip L I) (clip L J) := by
  by_contra hd
  exact h (meets_of_clip hd)

theorem meets_mono {I J K : PP.Iv} (h : I.Meets J) (hJK : J.Sub K) : I.Meets K := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hJK
  exact ⟨by omega, by omega⟩

/-- A current guard that meets an admissible `S` lies in `S` ((A2′): `S` is a union of cells; (G1):
a current guard lies in a stored cell). -/
theorem guard_sub_of_meets {par : PP.RegParams} {H : List I1Geom.BirthRec} (hH : I1Geom.Adm par H)
    {β : I1Geom.BirthRec} (hβ : β ∈ H) {P : PP.Core} (hP : P ∈ (I1Geom.fReg par H β.k).cores)
    (hm : P.guard.Meets β.S) : P.guard.Sub β.S := by
  obtain ⟨c, hc, hsub⟩ := I1Geom.guard_in_cell hH β.k P hP
  exact PP.A2.sub_trans hsub ((hH.2.2 β hβ).guard c hc (I1Geom.meets_of_sub_of_meets hsub hm))

/-! ## Bookings and guard inclusion -/

theorem asgAtom_iff {Z : GState L} {B : PP.Iv} {j : Z.st.aIdx} (hj : ¬ (Z.st.atom j).IsTable) :
    AsgAtom Z B j ↔ ∃ c ∈ (Z.st.atom j).book, (Z.st.part.cell c ∩ clip L B).Nonempty := by
  unfold AsgAtom
  cases h : (Z.st.atom j).kind with
  | table K ρ => exact absurd ⟨K, ρ, h⟩ hj
  | bare src => exact Iff.rfl
  | pos p x α I0 => exact Iff.rfl

theorem disjoint_phys {Z : GState L} {B : PP.Iv} {bk : Finset (Fin Z.st.part.n)}
    (h : ¬ ∃ c ∈ bk, (Z.st.part.cell c ∩ clip L B).Nonempty) :
    Disjoint (Z.st.part.phys bk) (clip L B) := by
  unfold Partition.phys
  rw [Finset.disjoint_biUnion_left]
  intro c hc
  rw [Finset.disjoint_iff_inter_eq_empty]
  exact Finset.not_nonempty_iff_eq_empty.mp fun hne => h ⟨c, hc, hne⟩

theorem mem_clip_ivOf {T : Finset (Fin L)} {i : Fin L} (hi : i ∈ T) : i ∈ clip L (ivOf T) := by
  rw [mem_clip]
  unfold ivOf
  rw [dite_eq_left ⟨i, hi⟩]
  refine ⟨?_, ?_⟩
  · show ((T.min' ⟨i, hi⟩).val : ℤ) ≤ (i.val : ℤ)
    exact_mod_cast T.min'_le i hi
  · show (i.val : ℤ) ≤ ((T.max' ⟨i, hi⟩).val : ℤ)
    exact_mod_cast T.le_max' i hi

theorem sub_snap (cells : List PP.Iv) (I : PP.Iv) : I.Sub (PP.snap cells I) :=
  ⟨PP.foldl_min_le _ _, PP.le_foldl_max _ _⟩

/-- `S = guardIv Z R B` contains the bookings of the atoms assigned to `B` (the hypothesis `hA2`
of `b5_asg_in` for the rule's guard). -/
theorem asgSites_sub_guard (Z : GState L) (R : PP.Reg) (B : PP.Iv) :
    asgSites Z B ⊆ clip L (guardIv Z R B) := by
  intro i hi
  have hne : (asgSites Z B).Nonempty := ⟨i, hi⟩
  have h1 : i ∈ clip L (hullS (PP.snap R.cells B) (asgSites Z B)) := by
    unfold hullS
    rw [ite_eq_left hne]
    refine clip_mono ?_ (mem_clip_ivOf hi)
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  exact clip_mono (sub_snap _ _) h1

/-! ## Frame locality -/

/-- A record supported on `X` in the working frame, with a frame that splits over `X`, is supported
on `X` in physical values (Lemma T-sup for the frame). -/
theorem phys_loc {X : Finset (Fin L)} {R V W₁ W₂ : Op L} (hR : Loc X R) (hV : V = W₁ * W₂)
    (hU₂ : IsU W₂) (hW₁ : Loc X W₁) (hW₂ : Loc Xᶜ W₂) : Loc X (star V * R * V) := by
  subst hV
  have hM : Loc X (star W₁ * R * W₁) := ((loc_star hW₁).mul hR).mul hW₁
  have hc : Commute W₂ (star W₁ * R * W₁) := hW₂.commute hM disjoint_compl_left
  have e : star (W₁ * W₂) * R * (W₁ * W₂) = star W₁ * R * W₁ := by
    calc star (W₁ * W₂) * R * (W₁ * W₂) = star W₂ * (star W₁ * R * W₁) * W₂ := by
          simp only [star_mul, mul_assoc]
      _ = star W₂ * W₂ * (star W₁ * R * W₁) := by
          rw [mul_assoc (star W₂) _ W₂, ← hc.eq, ← mul_assoc]
      _ = star W₁ * R * W₁ := by rw [hU₂.1, one_mul]
  rw [e]
  exact hM

end I1UBirth
