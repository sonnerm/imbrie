import imbrie.QPBXTCCls
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase

/-! # QPClsWinChk · truth checks on the Y deletion classes of `QPBXTCCls` (roadmap M7)

Round of 2026-12-08. Log: `QP_CLSWIN_log.md`.

**§1 The root.** Every term of `ltYCx` is a `CLEx.shell` node, whose shadow `toL` is a carrier *word*;
`QPBXTCCertYC.topInfo` reads only `.un (.shell …)`. So `topInfo (toL τ) = none` at every term
(`topInfo_ltYCx`), and `clsPaper` never says `outer` or `pstar` there (`clsPaper_ne_outer`,
`clsPaper_ne_pstar`); its cores are the whole local history (`csF_eq_hist`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QPClsWin

open CLEx QPBXTCSel QPBXTCCert QPBXTCCertYC QUY2Erase
  QPBXTCCls

/-! ## 1. The root of a term and `topInfo` -/

section Root
variable {L : ℕ}

/-- The labelings of a shell monomial are `CLEx.shell` nodes with the same tag, whose principal is a
labeling of the principal and whose connectors are labelings of the connectors. -/
theorem labelingsC_shell {pl : PlanC L} {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {p : CEx L}
    {n : ℕ} {nums : Fin n → NumD L} {cs : Fin n → CEx L} {τ : CLEx L}
    (hτ : τ ∈ labelingsC pl (.shell σ c κ0 p n nums cs)) :
    ∃ (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : CLEx L) (S : Fin n → Finset (Fin L))
      (z z' : Fin n → Config L) (as : Fin n → CLEx L),
      τ = .shell σ c κ0 S0 z0 z0' a0 n nums S z z' as ∧ a0 ∈ labelingsC pl p ∧
        ∀ k, as k ∈ labelingsC pl (cs k) := by
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
  obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
  refine ⟨_, _, _, a0, _, _, _, _, rfl, ha0, fun k => ?_⟩
  have hk := mem_choices_iff hf k
  simp only [List.mem_flatMap, List.mem_map] at hk
  obtain ⟨w, -, b, hb, hfk⟩ := hk
  show (f k).2 ∈ _
  rw [← hfk]
  exact hb

end Root

section RootF
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ}

/-- **`topInfo` is `none` at every term of every shell** (no hypothesis). -/
theorem topInfo_ltYCx {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) :
    topInfo (toL τ) = none := by
  obtain ⟨S0, z0, z0', a0, S, z, z', as, rfl, -, -⟩ := labelingsC_shell hτ
  rfl

/-- **`clsPaper` never says `outer` at a term of `ltYCx`.** -/
theorem clsPaper_ne_outer {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) (σ : SInfo L) :
    clsPaper F γ pr zs L ω j i t τ σ ≠ some .outer := by
  intro h
  have h' := clsN_outer_iff.mp h
  rw [topInfo_ltYCx hτ] at h'
  exact absurd h' (by simp)

/-- **`clsPaper` never says `pstar` at a term of `ltYCx`**: no maximal core is chosen. -/
theorem clsPaper_ne_pstar {pr : ClsPar} {zs : ZsO F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) (σ : SInfo L) :
    clsPaper F γ pr zs L ω j i t τ σ ≠ some .pstar := by
  intro h
  change clsN _ _ _ _ _ _ _ = _ at h
  rw [topInfo_ltYCx hτ] at h
  unfold clsN at h
  have hp : ¬ PstarN (histF F γ L ω j i) (none : Option (SInfo L)) σ := by
    rintro ⟨b, hb, -⟩
    simp [pstarOf] at hb
  split_ifs at h <;> simp_all

/-- **The cores of `clsPaper` are the whole local history** (no core is removed). -/
theorem csF_eq_hist {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) :
    csF F γ ω j i τ = histF F γ L ω j i := by
  unfold csF
  rw [topInfo_ltYCx hτ]
  simp [coresOf, pstarOf]

end RootF

/-! ## 2. Every tag is the tag of a run shell; grades are positive (`GradePosR`, proved) -/

section Tags
variable {F : RuleFam} {γ : ℝ}

/-- The tag of a shell of some state of the run. -/
def RunTag (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ) (σ : SInfo L) : Prop :=
  ∃ (j' : ℕ) (i : (St F γ ω L j').ord.idx) (t : ShellIx (St F γ ω L j').aIdx),
    σ = sinfo (F.Pr γ ω) j' (F.runAt γ ω L j').1 i t

/-- **Every node of a term of `ltYCx` carries the tag of a run shell** (no hypothesis). -/
theorem tags_run {cut : CutFam F γ} {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ p ∈ shellRows plusAt val (toL τ), RunTag F γ ω L p.1 := by
  intro p hp
  have hclt := QPBXTCStruct.clt_root F γ ω L (cut L ω j i t) j i t τ hτ
  have hall : QPBXTCRows.CAll (RunTag F γ ω L) τ :=
    cAll_of_clt (fun σ κ0 n nums h => by
      obtain ⟨j', i', t', hσ, -⟩ := h
      exact ⟨j', i', t', hσ⟩) τ hclt
  exact (QPBXTCRows.shellRows_toL plusAt val _ τ hall p hp).1

/-- A run tag has at most three windows. -/
theorem RunTag.wins_le {ω : Disorder} {L : ℕ} {σ : SInfo L} (h : RunTag F γ ω L σ) :
    σ.wins.length ≤ 3 := by
  obtain ⟨j', i, t, rfl⟩ := h
  simpa [sinfo] using depths_length_le t

/-- A tagged row belongs to a node of `shellRows`. -/
theorem mem_tagged' {L : ℕ} {plusAt : ℕ → Config L} {val : KRow → ℝ} {τ : LEx L}
    {x : SInfo L × KRow} (hx : x ∈ tagged plusAt val τ) :
    ∃ p ∈ shellRows plusAt val τ, p.1 = x.1 ∧ x.2 ∈ p.2 := by
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
  exact ⟨p, hp, rfl, hh⟩

variable {C θ0 β' : ℝ} {K : Count.Consts}

/-- **GRADE-POS (proved)** for every family with a legal run and every cut: the tag of a node is the tag
of a run shell, whose grade is the grade of an ordinary record, `≥ 1` by `J0`. -/
theorem gradePosR_of_legal (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (cut : CutFam F γ) :
    GradePosR F γ cut := by
  intro L ω j i t hf τ hτ _ x hx
  obtain ⟨p, hp, he, -⟩ := mem_tagged' hx
  obtain ⟨j', i', t', hσ⟩ := tags_run hτ _ _ p hp
  rw [← he, hσ]
  exact ((QPFacts.run_inv h hf.1 L j').1.wf.j0.ord i').2.1

/-- **GRADE-POS at `F3`** (every `q`, every cut). -/
theorem gradePosR_F3 (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3 P q).InRange γ)
    (cut : CutFam (QXFinal3.F3 P q) γ) : GradePosR (QXFinal3.F3 P q) γ cut :=
  gradePosR_of_legal (QXFinal.legal_X P.densityBound hγ) cut

end Tags

/-! ## 3. No tagged row has an empty active set -/

section Empty
variable {L : ℕ}

/-- `mtrans` keeps only rows of nonzero value, on lists of at most three rows. -/
theorem mtrans_ne_zero (val : KRow → ℝ) :
    ∀ l : List KRow, l.length ≤ 3 → ∀ r ∈ mtrans val l, val r ≠ 0 := by
  intro l hl r hr
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [mtrans] at hr
  · simp only [mtrans] at hr
    split_ifs at hr <;> simp_all
  · simp only [mtrans] at hr
    split_ifs at hr with h1 h2 h2
    · simp at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hr
      rw [hr]; exact h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hr
      rw [hr]; exact h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h1
      · exact h2
  · simp only [mtrans] at hr
    generalize hf : [a, b, c].filter (fun h => decide (val h ≠ 0)) = f at hr
    have hne : ∀ x ∈ f, val x ≠ 0 := fun x hx => by
      rw [← hf] at hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    rcases f with _ | ⟨x, _ | ⟨y, _ | ⟨z, f⟩⟩⟩
    · simp at hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact hne _ (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | h
      · exact hne _ (by simp)
      · exact hne _ (by simp)
      · split_ifs at h <;> subst h <;> exact hne _ (by simp)
    · exact hne _ (by simpa using hr)
  · simp only [List.length_cons] at hl
    omega

/-- The active set of a row of `krows` is the symmetric difference of its two labels. -/
theorem act_krows {σ : SInfo L} {plusAt : ℕ → Config L} {z z' : Config L} {r : KRow}
    (hr : r ∈ krows σ plusAt z z') : act r = (r.z \ r.z') ∪ (r.z' \ r.z) := by
  obtain ⟨I, -, rfl⟩ := List.mem_map.1 hr
  unfold act
  refine Finset.filter_true_of_mem fun x hx => ?_
  rcases Finset.mem_union.mp hx with h | h
  · exact (QPBXR1.mem_dset.mp (Finset.mem_sdiff.mp h).1).2
  · exact (QPBXR1.mem_dset.mp (Finset.mem_sdiff.mp h).1).2

/-- A row of `krows` with an empty active set has equal labels. -/
theorem labels_eq_of_act_empty {σ : SInfo L} {plusAt : ℕ → Config L} {z z' : Config L} {r : KRow}
    (hr : r ∈ krows σ plusAt z z') (he : act r = ∅) : r.z = r.z' := by
  rw [act_krows hr, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
    Finset.sdiff_eq_empty_iff_subset] at he
  exact Finset.Subset.antisymm he.1 he.2

/-- The actual row function vanishes on equal labels. -/
theorem actRow_eq_zero (F : RuleFam) (γ : ℝ) (ω : Disorder) {h : KRow} (he : h.z = h.z') :
    QPT2RL.actRow F γ L ω h = 0 := by
  unfold QPT2RL.actRow
  rw [he, sub_self]

end Empty

section EmptyF
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ}

/-- **Every tagged row of a term of `ltYCx` has a nonempty active set** (no hypothesis): rows of value
`0` are dropped by `mtrans`, and a row with equal labels has value `0`. So the "empty active set"
half of the thin class (56) is vacuous on the record. -/
theorem act_nonempty_tagged {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F) (γ := γ) ω τ) : (act x.2).Nonempty := by
  obtain ⟨p, hp, -, hxp⟩ := mem_tagged' hx
  have hw := (tags_run hτ _ _ p hp).wins_le
  obtain ⟨z, z', hz⟩ := shellRows_form _ _ (toL τ) p hp
  rw [hz] at hxp
  have hlen : (krows p.1 (plusRun F γ ω L) z z').length ≤ 3 := by simpa [krows] using hw
  have hv := mtrans_ne_zero _ _ hlen _ hxp
  have hk := QPBXTCRows.mem_mtrans _ _ _ hxp
  rw [Finset.nonempty_iff_ne_empty]
  exact fun he => hv (actRow_eq_zero F γ ω (labels_eq_of_act_empty hk he))

/-- On tagged rows, thin (56) is the hull-length test alone. -/
theorem thinRow_tagged_iff {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t)
    {x : SInfo L × KRow} (hx : x ∈ tagF (F := F) (γ := γ) ω τ) (δ : ℝ) (n : ℕ) :
    ThinRow δ n x.2 ↔ ((hullLen x.2 : ℤ) : ℝ) < δ * n := by
  constructor
  · rintro (he | h)
    · exact absurd he (Finset.nonempty_iff_ne_empty.mp (act_nonempty_tagged hτ hx))
    · exact h
  · exact Or.inr

end EmptyF

/-! ## 4. Windows: the copies of a node cut ONE label pair with their own windows -/

section Windows
variable {L : ℕ}

/-- The row of a node at the window `I` (the summand of `krows`). -/
def rowAt (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) (I : PP.Iv) : KRow :=
  ⟨σ.clock, I, dset z (plusAt σ.clock) I, dset z' (plusAt σ.clock) I⟩

theorem krows_eq (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) :
    krows σ plusAt z z' = σ.wins.map (rowAt σ plusAt z z') := rfl

theorem mem_act {h : KRow} {x : ℤ} :
    x ∈ act h ↔ x ∈ (h.z \ h.z') ∪ (h.z' \ h.z) ∧ h.I.lo ≤ x ∧ x ≤ h.I.hi := by
  unfold act
  exact Finset.mem_filter

/-- **The active set of a copy is the cut of the active set of any copy with a larger window.** So two
copies of one node have the same active set iff the larger one has no active site outside the smaller
window; nothing in the record forces that. -/
theorem act_rowAt_sub (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) {I I' : PP.Iv}
    (hlo : I'.lo ≤ I.lo) (hhi : I.hi ≤ I'.hi) :
    act (rowAt σ plusAt z z' I) =
      (act (rowAt σ plusAt z z' I')).filter fun x => I.lo ≤ x ∧ x ≤ I.hi := by
  have key : ∀ (u : Config L) (J : PP.Iv) (x : ℤ), x ∈ dset u (plusAt σ.clock) J ↔
      (∃ s : Fin L, u s ≠ plusAt σ.clock s ∧ ((s : ℕ) : ℤ) = x) ∧ J.lo ≤ x ∧ x ≤ J.hi :=
    fun _ _ _ => QPBXR1.mem_dset
  ext x
  rw [Finset.mem_filter, mem_act, mem_act]
  show (x ∈ dset z (plusAt σ.clock) I \ dset z' (plusAt σ.clock) I ∪
        dset z' (plusAt σ.clock) I \ dset z (plusAt σ.clock) I) ∧ I.lo ≤ x ∧ x ≤ I.hi ↔
    ((x ∈ dset z (plusAt σ.clock) I' \ dset z' (plusAt σ.clock) I' ∪
        dset z' (plusAt σ.clock) I' \ dset z (plusAt σ.clock) I') ∧ I'.lo ≤ x ∧ x ≤ I'.hi) ∧
      I.lo ≤ x ∧ x ≤ I.hi
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_sdiff, key, key, key, key]
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨⟨?_, by omega, by omega⟩, h1, h2⟩
    rcases h with ⟨⟨hs, -⟩, hn⟩ | ⟨⟨hs, -⟩, hn⟩
    · exact Or.inl ⟨⟨hs, by omega, by omega⟩, fun hc => hn ⟨hc.1, h1, h2⟩⟩
    · exact Or.inr ⟨⟨hs, by omega, by omega⟩, fun hc => hn ⟨hc.1, h1, h2⟩⟩
  · rintro ⟨⟨h, -, -⟩, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    rcases h with ⟨⟨hs, -⟩, hn⟩ | ⟨⟨hs, -⟩, hn⟩
    · exact Or.inl ⟨⟨hs, h1, h2⟩, fun hc => hn ⟨hc.1, by omega, by omega⟩⟩
    · exact Or.inr ⟨⟨hs, h1, h2⟩, fun hc => hn ⟨hc.1, by omega, by omega⟩⟩

/-- Thinness depends only on the active set. -/
theorem thinRow_congr {h h' : KRow} (he : act h = act h') (δ : ℝ) (n : ℕ) :
    ThinRow δ n h ↔ ThinRow δ n h' := by
  have hl : hullLen h = hullLen h' := by
    unfold hullLen
    simp only [he]
  unfold ThinRow
  rw [he, hl]

/-! ### Exhibit: one label pair, two nested windows, one thin copy and one that is not -/

/-- The outer copy: clock `5`, window `[0, 10]`, the pair differs at `0` and `5`. -/
def rowOut : KRow := ⟨5, ⟨0, 10, by norm_num⟩, {0, 5}, ∅⟩

/-- The inner copy of the same pair: window `[3, 7]`, so it sees only the site `5`. -/
def rowIn : KRow := ⟨5, ⟨3, 7, by norm_num⟩, {5}, ∅⟩

theorem act_rowOut : act rowOut = {0, 5} := by
  ext x
  simp only [act, rowOut, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem act_rowIn : act rowIn = {5} := by
  ext x
  simp only [act, rowIn, Finset.sdiff_empty, Finset.empty_sdiff, Finset.union_empty, Finset.mem_filter,
    Finset.mem_singleton]
  omega

/-- The inner copy is the window cut of the outer one (as `act_rowAt_sub` says of `krows`). -/
theorem act_rowIn_cut : act rowIn = (act rowOut).filter fun x => (3 : ℤ) ≤ x ∧ x ≤ 7 := by
  rw [act_rowIn, act_rowOut]
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem hullLen_rowOut : hullLen rowOut = 5 := by
  have hn : (act rowOut).Nonempty := by rw [act_rowOut]; exact ⟨0, by simp⟩
  have hmin : (act rowOut).min' hn = 0 := by
    refine le_antisymm (Finset.min'_le _ _ (by rw [act_rowOut]; simp)) (Finset.le_min' _ _ _ ?_)
    intro y hy; rw [act_rowOut] at hy; simp at hy; omega
  have hmax : (act rowOut).max' hn = 5 := by
    refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ _ (by rw [act_rowOut]; simp))
    intro y hy; rw [act_rowOut] at hy; simp at hy; omega
  unfold hullLen
  simp only [hn, ↓reduceDIte, hmin, hmax, sub_zero]

theorem hullLen_rowIn : hullLen rowIn = 0 := by
  have hn : (act rowIn).Nonempty := by rw [act_rowIn]; exact ⟨5, by simp⟩
  have hmin : (act rowIn).min' hn = 5 := by
    refine le_antisymm (Finset.min'_le _ _ (by rw [act_rowIn]; simp)) (Finset.le_min' _ _ _ ?_)
    intro y hy; rw [act_rowIn] at hy; simp at hy; omega
  have hmax : (act rowIn).max' hn = 5 := by
    refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ _ (by rw [act_rowIn]; simp))
    intro y hy; rw [act_rowIn] at hy; simp at hy; omega
  unfold hullLen
  simp only [hn, ↓reduceDIte, hmin, hmax, sub_self]

/-- **The exhibit** (`δ = 1/12`, grade `12`, so `δ n = 1`): the outer copy, whose window contains the
whole activity, is NOT thin (hull `5`); the inner copy of the same label pair IS thin (hull `0`). -/
theorem window_exhibit : ¬ ThinRow (1 / 12) 12 rowOut ∧ ThinRow (1 / 12) 12 rowIn := by
  constructor
  · rintro (he | hl)
    · rw [act_rowOut] at he
      exact absurd he (by simp)
    · rw [hullLen_rowOut] at hl
      norm_num at hl
  · right
    rw [hullLen_rowIn]
    norm_num

/-- The node of the two copies: clock `5`, grade `12`, windows `[0, 10] ⊇ [3, 7]`. -/
def nodeW (L : ℕ) : SInfo L := ⟨5, .base, 12, 1, ∅, [⟨0, 10, by norm_num⟩, ⟨3, 7, by norm_num⟩], ∅⟩

/-- **`clsN` charges the node to thin because of the inner copy**, although the node's active hull
(the outer copy's) has length `5 ≥ δ n = 1`: the Lean thin class is strictly larger than the class
"the node's active hull is short" whenever a window misses part of the activity. -/
theorem clsN_nodeW (L : ℕ) :
    clsN [] none [rowOut, rowIn] False ⟨1 / 12, 1, 0, 2⟩ (fun _ => 1) (nodeW L) = some .thin ∧
      clsN [] none [rowOut] False ⟨1 / 12, 1, 0, 2⟩ (fun _ => 1) (nodeW L) = none := by
  have hpre : ¬ PrebN ([] : List PX.FH.BirthRec) (nodeW L) := by
    rintro ⟨b, hb, -⟩
    simp at hb
  constructor
  · unfold clsN
    have ht : ∃ h ∈ [rowOut, rowIn], ThinRow (1 / 12) (nodeW L).grade h :=
      ⟨rowIn, by simp, window_exhibit.2⟩
    simp only [hpre, ht, reduceCtorEq, ↓reduceIte]
  · rw [clsN_none_iff]
    refine ⟨by simp, hpre, id, ?_, ?_, ?_⟩
    · intro h hh
      simp only [List.mem_singleton] at hh
      subst hh
      exact window_exhibit.1
    · rintro ⟨b, hb, -⟩
      simp [pstarOf] at hb
    · intro h _ hsr
      rcases hsr with ⟨_, _, _, _, _, _, _, _, hle⟩
      norm_num [nodeW] at hle

end Windows

/-! ## 5. A class that is never assigned has its budget -/

section Free
variable {F : RuleFam} {γ : ℝ}

/-- **A class that a classification never assigns has its budget clause** (nonnegative budget
constants). In particular the zero-span clause is free as typed: any oracle that is `False` passes it;
its content is only what the OTHER clauses need from it. -/
theorem budR_of_never (cut : CutFam F γ) (k : YConsts) (cls : YClassR F γ) (d : Del)
    (hB : 0 ≤ 4 * k.Cch * k.q0 ∧ 0 ≤ 2 * k.CA * k.CG ∧ 0 ≤ 8 * k.Cθ ∧ 0 ≤ k.Bsh)
    (hnv : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx) (τ : CLEx L) (σ : SInfo L), cls L ω j i t τ σ ≠ some d)
    (hd : d ≠ .small) : BudR F γ cut k cls d := by
  intro L ω j i t _ τ _ _
  have hn : (0 : ℝ) ≤ grade F γ ω L j i := Nat.cast_nonneg _
  have hE : clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) d = ∅ := by
    ext x
    simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    show ¬ effC k (cls L ω j i t τ _) _ = some d
    unfold effC
    split_ifs with h1 h2 h3
    · simp
    · simpa using Ne.symm hd
    · simp
    · exact hnv L ω j i t τ _
  cases d
  · exact ⟨by rw [hE]; simp, fun x hx => by rw [hE] at hx; simp at hx⟩
  · trivial
  · exact ⟨plyEmpty _ _ _ _ _ hE (mul_nonneg hB.1 hn)⟩
  · exact ⟨plyEmpty _ _ _ _ _ hE (mul_nonneg hB.2.1 hn)⟩
  · exact ⟨plyEmpty _ _ _ _ _ hE (mul_nonneg hB.2.2.1 hn)⟩
  · exact ⟨plyEmpty _ _ _ _ _ hE (mul_nonneg zero_le_one hn)⟩
  · show ∑ x ∈ clsSet _ _ .short, _ ≤ _
    rw [hE, Finset.sum_empty]
    exact mul_nonneg hB.2.2.2 hn

/-- **At `clsPaper`, the outer and `P_*` budget clauses hold for a trivial reason**: the classes are
empty (§1). They carry no information about the paper's outer and `P_*` deletions. -/
theorem budOuter_clsPaper_trivial (cut : CutFam F γ) (k : YConsts) (pr : ClsPar) (zs : ZsO F γ) :
    BudOuterR F γ cut k (clsPaper F γ pr zs) := by
  intro L ω j i t _ τ hτ _
  have hE : clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k (clsPaper F γ pr zs) τ)
      .outer = ∅ := by
    ext x
    simp only [clsSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    show ¬ effC k (clsPaper F γ pr zs L ω j i t τ _) _ = some .outer
    unfold effC
    split_ifs with h1 h2 h3
    · simp
    · simp
    · simp
    · exact clsPaper_ne_outer hτ _
  exact ⟨by rw [hE]; simp, fun x hx => by rw [hE] at hx; simp at hx⟩

end Free

end QPClsWin

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

set_option linter.unusedSectionVars false

namespace QPClsWin
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open QPBXTCCls
variable {F : RuleFam} {γ : ℝ}
variable {C θ0 β' : ℝ} {K : Count.Consts}

theorem gradePosR_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (cut : CutFam (QXFinal3.F3g Crec P q) γ) : GradePosR (QXFinal3.F3g Crec P q) γ cut :=
  gradePosR_of_legal (QXFinal.legal_X P.densityBound hγ) cut

end QPClsWin
