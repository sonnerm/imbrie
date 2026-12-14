import imbrie.QRL6V2
import imbrie.QRL6E
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.PPDefs
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPBXTCLinkF3
import imbrie.QRL6

/-! # QRM7 W11: the `P_*` budget clause, `BudPstarR` at `(zsQ₀, any ps)` (M7, round of 2026-12-09)

New file; no existing file edited.

**Result (`w11_budPstarR`).** At `F3g Crec P qStar`, `cutYO (2/3)`, `kTg Crec`, `clsW (prPaper KA p') zsQ₀ ps`
(every `ps`, in particular `psProj`), `BudPstarR` follows from
* `hPP : PointPlyStmtV2` (at most 18 copies per projected point and dyadic grade bin, not `zsQ₀`),
* `hG : GradeTagsStmt` (M7 W2, grade `≤ n`; stated below in the shape of `QUNCWin.grade_tags` at `F3g`),
* `hIn : W11InsideStop` (**the obstruction, see below**),
* `hR : W11Range` (footprint site range `< L`, needed for the monotonicity of the projection `piS`).

The proof is `plyOneAnchor` with cap `n`, `B = 1`: a `P_*` copy's node has a footprint site `x₁` in the cell
(`InCell`, the guard `S` or the quantum interval `B`) of the maximal core `b*`; if the footprint is not inside
the cell, some other footprint site `x₂` is outside, so the node's projected hull contains one of the four
ends `π S.lo, π S.hi, π B.lo, π B.hi` of the cell. Point ply: `≤ 4 · 18 = 72 ≤ 270 = P₀` per dyadic bin.
(The cell `S ∪ B` is two intervals in the record, so there are up to 4 ends, not 2; `72 ≤ 270` still.)

**Obstruction (stuck exit, named).** The step "the footprint lies inside the cell of `b*` ⇒ the node's
principal is a `StopAt` (`zsStop₀`)" is NOT proved. In the paper this is `OneCell`. In Lean two links are missing:
(i) the leaves of the actual tree below `q ++ [0]` (`QUY1Tree.below`, `leafCells`) are not related to the
footprint `FootN σ` (windows and contact sites) of the node `σ` at `q`: there is no TREE-LINK lemma "leaf sites
below the principal are footprint sites"; (ii) the cell of `b*` (the record's `S`, `B` at the birth) is not
related to a single root cell of `QUY1Tree.rootCell (St F γ ω L j)` (cells only merge, but no lemma says the
birth cell lies in one final-state cell). The hereditary side is fine: `OneCell` at `p` gives `OneCell` at
`p ++ [0]` because `below t (p ++ [0]) ⊆ below t p`; `StopAt` is `StopClass23`, whose first disjunct is `OneCell`,
and `zsStop₀` is `∃ q, ShO … q σ ∧ StopAt (q ++ [0])`, i.e. exactly the node's own principal. So the step
yields `zsStop₀` (not just `zsStop`) once (i) and (ii) hold. It also needs `ShO` for the tagged node
(`QRL6C.tagPF_shO`, under `RootShapeStmt`). All of this is packaged in `W11InsideStop`, stated at an arbitrary
oracle `Z`, with the witness `w11InsideStop_top` (`Z = ⊤`).
`W11Range` is a second, minor assumption: windows `wins` of an `SInfo` carry no range bound, and `pePi_mono`
needs the larger of two compared sites to be `< L`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPBXM QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PP PX.FH CLEx QPBXTCCertYC QUY2Erase QPBXTCCls QPClsWin QPBXTCLink QRL6

/-! ## 1. The grade bound (M7 W2), at `F3g` -/

section Grade

/-- **`grade_tags` at `F3g`** (M7 W2; the shape of `QUNCWin.grade_tags` with `F3` replaced by `F3g Crec P q`):
at a capped shell, every row of every labeling of the root has grade at most the root's. -/
def GradeTagsStmt (Crec : QRPC.ConstRec) (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx),
    CapFail (QXFinal3.F3g Crec P q) γ L ω j i t → ∀ (cut : Note L → Bool) (plusAt : ℕ → Config L)
      (val : KRow → ℝ),
      ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t),
        ∀ p ∈ shellRows plusAt val (toL τ), p.1.grade ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i

/-- The grade bound on the tagged rows of the surviving terms (the form the budget uses). -/
def W11Grade (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ x ∈ tagF (F := F) (γ := γ) ω τ, x.1.grade ≤ grade F γ ω L j i

theorem w11_grade_of_stmt {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (h : GradeTagsStmt Crec P q γ) (cut : CutFam (QXFinal3.F3g Crec P q) γ) :
    W11Grade (QXFinal3.F3g Crec P q) γ cut := by
  intro L ω j i t hf τ hτ _ x hx
  have hx' : x ∈ tagged (plusRun (QXFinal3.F3g Crec P q) γ ω L) (QPT2RL.actRow (QXFinal3.F3g Crec P q) γ L ω)
      (toL τ) := hx
  unfold tagged at hx'
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx'
  obtain ⟨h', -, rfl⟩ := List.mem_map.mp hxp
  exact h L ω j i t hf (cut L ω j i t) _ _ τ hτ p hp

end Grade

/-! ## 2. The projection is monotone below `L` -/

section Mono
variable {L : ℕ}

theorem w11_piS_mono (X : State L) (O : Finset ℕ) {x x' : ℤ} (h : x ≤ x') (hL : x' < (L : ℤ)) :
    piS (QUY1Tree.rootCell X) O x ≤ piS (QUY1Tree.rootCell X) O x' := by
  by_cases h0 : 0 ≤ x'
  · exact QRL6E.pePi_mono X O h h0 hL
  · have e1 : x.toNat = 0 := by omega
    have e2 : x'.toNat = 0 := by omega
    unfold piS
    rw [e1, e2]

/-- **An interval crossed by the footprint**: a site inside `I`, a site outside, and the projection monotone
below `L`: the projected hull contains the projection of one of the two ends of `I`. -/
theorem w11_cross_iv (ρ : ℕ → ℕ) (O : Finset ℕ)
    (mono : ∀ x x' : ℤ, x ≤ x' → x' < (L : ℤ) → piS ρ O x ≤ piS ρ O x')
    (σ : SInfo L) (I : Iv) {x₁ x₂ : ℤ} (h1 : FootN σ x₁) (h2 : FootN σ x₂) (hI1 : InIv I x₁)
    (hI2 : ¬ InIv I x₂) (hx₁ : x₁ < (L : ℤ)) (hx₂ : x₂ < (L : ℤ)) :
    ProjHull ρ O σ (piS ρ O I.lo) ∨ ProjHull ρ O σ (piS ρ O I.hi) := by
  obtain ⟨a, b⟩ := hI1
  unfold InIv at hI2
  by_cases hl : x₂ < I.lo
  · left
    exact ⟨x₂, x₁, h2, h1, mono _ _ hl.le (by omega), mono _ _ a hx₁⟩
  · right
    have hh : I.hi < x₂ := by
      by_contra hc
      exact hI2 ⟨by omega, by omega⟩
    exact ⟨x₁, x₂, h1, h2, mono _ _ b (by omega), mono _ _ hh.le hx₂⟩

end Mono

/-! ## 3. The two named hypotheses -/

section Hyp
variable (F : RuleFam) (γ : ℝ)

/-- The four ends of the cell of a birth (`S` and `B`), projected. -/
def W11Ends (ρ : ℕ → ℕ) (O : Finset ℕ) (b : PX.FH.BirthRec) : Finset ℕ :=
  {piS ρ O b.S.lo, piS ρ O b.S.hi, piS ρ O b.B.lo, piS ρ O b.B.hi}

theorem w11_ends_card (ρ : ℕ → ℕ) (O : Finset ℕ) (b : PX.FH.BirthRec) : (W11Ends ρ O b).card ≤ 4 := by
  unfold W11Ends
  exact Finset.card_le_four

/-- **THE OBSTRUCTION (named stuck exit): inside the cell of `b*` ⇒ `Z`** (paper: `OneCell` ⇒ stop).
At a surviving term of a capped shell, a non-root tagged node that is not prebirth (younger than every birth
meeting it) and whose whole footprint lies in the cell `S ∪ B` of the maximal core `b*` is excluded by the
oracle `Z`. For `Z = zsQ₀` this is "the node's principal `q ++ [0]` is a `StopAt` (`OneCell`)"; see the top note. -/
def W11InsideStop (Z : ZsO F γ) (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ x ∈ tagF (F := F) (γ := γ) ω τ, rootInfo τ ≠ some x.1 → ¬ PrebN (histF F γ L ω j i) x.1 →
        ∀ b, bstar (histF F γ L ω j i) (rootInfo τ) (tagF (F := F) (γ := γ) ω τ) = some b →
          (∀ y, FootN x.1 y → InCell b y) → Z L ω j i t τ x.1

/-- **Site range** (minor assumption): footprint sites of tagged nodes lie below `L`. (Re-frozen 2026-12-09,
clip-to-Λ: the second conjunct "cell sites of the history lie below `L`" was false, collars protrude, and is not
needed: `w11_cross_iv` only uses the end of `I` that is bracketed by two footprint sites.) -/
def W11Range (cut : CutFam F γ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ x ∈ tagF (F := F) (γ := γ) ω τ, ∀ y, FootN x.1 y → y < (L : ℤ)

variable {F γ}

/-- **Satisfiability witness**: at the full oracle `Z = ⊤` the statement is trivial. -/
theorem w11InsideStop_top (cut : CutFam F γ) : W11InsideStop F γ (fun _ _ _ _ _ _ _ => True) cut :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

end Hyp

/-! ## 4. Class membership -/

section Cls
variable {L : ℕ} {H : List PX.FH.BirthRec} {rt : Option (SInfo L)} {tl : List (SInfo L × KRow)}
  {rs : List KRow} {zs ps : Prop} {pr : ClsPar} {tg : PX.FH.BirthRec → ℕ} {σ : SInfo L}

theorem w11_clsNW_pstar (h : clsNW H rt tl rs zs ps pr tg σ = some .pstar) :
    rt ≠ some σ ∧ ¬ (PrebN H σ ∨ ps) ∧ ¬ zs ∧ PstarW H rt tl σ := by
  unfold clsNW at h
  split_ifs at h <;>
    first
    | exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    | (exfalso; simp at h)

theorem w11_effC_pstar {k : YConsts} {c : Option Del} (h : effC k c σ = some .pstar) : c = some .pstar := by
  unfold effC at h
  split_ifs at h <;> first | exact h | (exfalso; simp at h)

end Cls

/-! ## 5. The generic budget -/

section Main
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {k : YConsts} {pr : ClsPar} {Z ps : ZsO F γ}

/-- **`BudPstarR` from the point ply, the grade bound, the inside-stop step and the site range**, generic in
the oracle `Z` (the `zs` argument of `clsW`) and `ps`; needs `4 · 18 ≤ P₀`. -/
theorem w11_budPstar_generic (hP0 : 72 ≤ k.P0) (hPP : QRL6V2.PointPlyZ F γ cut Z)
    (hG : W11Grade F γ cut) (hIn : W11InsideStop F γ Z cut) (hR : W11Range F γ cut) :
    BudPstarR F γ cut k (clsW F γ pr Z ps) := by
  intro L ω j i t hf τ hτ hne
  have hRf := hR L ω j i t hf τ hτ hne
  -- membership data of a `P_*` copy
  have key : ∀ v : Fin (tagF (F := F) (γ := γ) ω τ).length,
      v ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr Z ps) τ) .pstar →
      rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
        ¬ Z L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
        ¬ PrebN (histF F γ L ω j i) ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
        ∃ b, bstar (histF F γ L ω j i) (rootInfo τ) (tagF (F := F) (γ := γ) ω τ) = some b ∧
          ∃ x₁ x₂ : ℤ, FootN ((tagF (F := F) (γ := γ) ω τ).get v).1 x₁ ∧ InCell b x₁ ∧
            FootN ((tagF (F := F) (γ := γ) ω τ).get v).1 x₂ ∧ ¬ InCell b x₂ := by
    intro v hv
    simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hc := w11_effC_pstar hv
    obtain ⟨h1, h2, h3, b, hb, x₁, hx₁, hc1⟩ := w11_clsNW_pstar hc
    have hmem : (tagF (F := F) (γ := γ) ω τ).get v ∈ tagF (F := F) (γ := γ) ω τ := List.get_mem _ _
    refine ⟨h1, h3, fun hp => h2 (Or.inl hp), b, hb, ?_⟩
    by_cases hin : ∀ y, FootN ((tagF (F := F) (γ := γ) ω τ).get v).1 y → InCell b y
    · exact absurd (hIn L ω j i t hf τ hτ hne _ hmem h1 (fun hp => h2 (Or.inl hp)) b hb hin) h3
    · obtain ⟨x₂, hx₂⟩ := not_forall.mp hin
      obtain ⟨hx₂, hn⟩ := not_imp.mp hx₂
      exact ⟨x₁, x₂, hx₁, hc1, hx₂, hn⟩
  change Nonempty (PlyCert (clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr Z ps) τ)
      .pstar) (gr (tagF (F := F) (γ := γ) ω τ)) k.P0 1 (grade F γ ω L j i : ℝ))
  refine ⟨plyOneAnchor _ _ k.P0 1 (grade F γ ω L j i : ℝ) (grade F γ ω L j i : ℝ) (Nat.cast_nonneg _)
    (by simp) ?_ ?_⟩
  · intro v _
    exact_mod_cast hG L ω j i t hf τ hτ hne _ (List.get_mem _ _)
  · intro b'
    by_cases hb : ∃ b, bstar (histF F γ L ω j i) (rootInfo τ) (tagF (F := F) (γ := γ) ω τ) = some b
    · obtain ⟨b, hb⟩ := hb
      set ρ := QUY1Tree.rootCell (St F γ ω L j)
      set O := QRM7.repF F γ L ω j i
      have hsub : ((clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr Z ps) τ)
            .pstar).filter fun v => Nat.log 2 (gr (tagF (F := F) (γ := γ) ω τ) v) = b') ⊆
          (W11Ends ρ O b).biUnion fun u =>
            Finset.univ.filter fun v : Fin (tagF (F := F) (γ := γ) ω τ).length =>
              rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
              ¬ Z L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
              Nat.log 2 ((tagF (F := F) (γ := γ) ω τ).get v).1.grade = b' ∧
              ProjHull ρ O ((tagF (F := F) (γ := γ) ω τ).get v).1 u := by
        intro v hv
        rw [Finset.mem_filter] at hv
        obtain ⟨hv1, hv2⟩ := hv
        obtain ⟨r1, r2, -, b3, hb2, x₁, x₂, f1, c1, f2, c2⟩ := key v hv1
        have hbb := Option.some.inj (hb.symm.trans hb2)
        subst hbb
        have hmem : (tagF (F := F) (γ := γ) ω τ).get v ∈ tagF (F := F) (γ := γ) ω τ := List.get_mem _ _
        have hbH : b ∈ histF F γ L ω j i := by
          have := bstar_mem hb
          unfold selCores at this
          exact (List.mem_filter.mp this).1
        have hx1 := hRf _ hmem x₁ f1
        have hx2 := hRf _ hmem x₂ f2
        have mono : ∀ x x' : ℤ, x ≤ x' → x' < (L : ℤ) → piS ρ O x ≤ piS ρ O x' :=
          fun x x' h hL => w11_piS_mono _ O h hL
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, W11Ends, Finset.mem_insert, Finset.mem_singleton]
        have hcross : ∃ u, (u = piS ρ O b.S.lo ∨ u = piS ρ O b.S.hi ∨ u = piS ρ O b.B.lo ∨
            u = piS ρ O b.B.hi) ∧ ProjHull ρ O ((tagF (F := F) (γ := γ) ω τ).get v).1 u := by
          unfold InCell at c1 c2
          replace c2 := not_or.mp c2
          rcases c1 with c1 | c1
          · rcases w11_cross_iv ρ O mono _ b.S f1 f2 c1 c2.1 hx1 hx2 with h | h
            · exact ⟨_, Or.inl rfl, h⟩
            · exact ⟨_, Or.inr (Or.inl rfl), h⟩
          · rcases w11_cross_iv ρ O mono _ b.B f1 f2 c1 c2.2 hx1 hx2 with h | h
            · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h⟩
            · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), h⟩
        obtain ⟨u, hu, hph⟩ := hcross
        refine ⟨u, hu, r1, r2, ?_, hph⟩
        simpa [gr] using hv2
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
      calc ∑ u ∈ W11Ends ρ O b, (Finset.univ.filter fun v : Fin (tagF (F := F) (γ := γ) ω τ).length =>
              rootInfo τ ≠ some ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
              ¬ Z L ω j i t τ ((tagF (F := F) (γ := γ) ω τ).get v).1 ∧
              Nat.log 2 ((tagF (F := F) (γ := γ) ω τ).get v).1.grade = b' ∧
              ProjHull ρ O ((tagF (F := F) (γ := γ) ω τ).get v).1 u).card
          ≤ ∑ _u ∈ W11Ends ρ O b, 18 := Finset.sum_le_sum fun u _ => hPP L ω j i t hf τ hτ hne u b'
        _ = (W11Ends ρ O b).card * 18 := by simp
        _ ≤ 4 * 18 := Nat.mul_le_mul_right _ (w11_ends_card ρ O b)
        _ ≤ k.P0 := by omega
    · have hb := not_exists.mp hb
      have hemp : ((clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsW F γ pr Z ps) τ)
            .pstar).filter fun v => Nat.log 2 (gr (tagF (F := F) (γ := γ) ω τ) v) = b') = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        rw [Finset.mem_filter] at hv
        obtain ⟨-, -, -, b, hb', -⟩ := key v hv.1
        exact hb b hb'
      rw [hemp]
      simp

end Main

/-! ## 6. The consumer's statement -/

section Consumer
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **M7 W11: `BudPstarR` at the consumer's objects** (every `ps`, in particular `psProj`; `KA`, `p'` free). -/
theorem w11_budPstarR (P : DisorderLaw) (γ : ℝ) (KA p' : ℝ) (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hPP : QRL6V2.PointPlyStmtV2 Crec P γ)
    (hG : GradeTagsStmt Crec P QUConst.qStar γ)
    (hIn : W11InsideStop (F3g Crec P QUConst.qStar) γ (QRL6V2.zsQ₀ Crec P γ)
      (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)))
    (hR : W11Range (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))) :
    BudPstarR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) :=
  w11_budPstar_generic (by norm_num [QPBXY.kTg, QPBXY.kT]) (hPP hγ)
    (w11_grade_of_stmt hG _) hIn hR

end Consumer

end QRM7
