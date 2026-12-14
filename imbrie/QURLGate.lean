import imbrie.QPRLT1
import imbrie.QPRLT2
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPT1PriceCount
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPT1Cover

/-! # QURLGate · the birth-gate halves of Lemma RL from the birth matrices (`t2_rl.tests_loc`, `tests`)

Round QA, worker QURL (on upstream `5f35a51`). Log: `QU_RL_log.md`.

**What a birth test reads.** `I1WAgree.GapOK W ω o Z q` reads the clock `Z.st.k`, the birth matrix
`RS.birthOp W.P Z C B` and the threshold `g_B = r_{Q_β} ε^{κ_B a_k}/2`; the box `Q_β = I1WRun.boxS`
depends only on the guard, the clock and the schedule (not on the sample: `RT.withRq` changes `rq`
only), and the radius `r_{Q_β}` only on the coordinates of `Q_β` and the bonds `[lo − 1, hi]`
(`radius_eq`, `radius_le`, `radius_pos`). So a test passes in a second run as soon as the birth
matrix is the same and the threshold is not larger and positive (`gapOK_transfer`).

* **Type II, the field `QPRLT2.RLT2Hyp.tests_loc`** (`tests_loc_of`): from
  `LegalRunHyp` (the actual
  births pass `GapOK` in the formal run at the full data, `QPT1Cover.gapOK_hA`; each has a hard site in
  its box, (A3) of `GF.admC_rule`), `ϑ = 1` on `(−∞, 1/4]`, `τ_0 > 0`, and ONE value statement,
  `LamT2` (Lemma RL (iv) at the birth blocks: the class's local formal run at `ext Q ω` has the full
  run's spectra of the birth blocks at every birth whose box lies in `Q`). At the extension the bond left of
  `Q` is `0`, so the local threshold is at most the full one; the hard site of the box lies in `Q`, so
  it is positive.
* **Type I, the field `tests`** (of `RLT1Hyp'`, verbatim in `QPRLK.RLT1Hyp''`; `tests_of`): from the
  witness's own `BirthTestsIn` and ONE value statement, `BirthOpT1` (the local run at the local sample
  has the witness run's birth matrix at every birth of the local history whose box lies in `Q`); the two
  thresholds are equal (the samples agree on the collared `box e`, which contains `Q_β` and the bond to
  its left). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.PW PX.RS QPRun

namespace QURLGate

/-! ## 1. The radius and the threshold of a birth read only the coordinates of its box -/

theorem radius_eq {Q : Birth.Geometry.Ival} {ω ω' : Disorder}
    (hs : ∀ x ∈ Q.sites, field ω x = field ω' x ∧ transverse ω x = transverse ω' x)
    (hb : ∀ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k = bond ω' k) :
    Birth.Records.radius Q ω = Birth.Records.radius Q ω' := by
  unfold Birth.Records.radius
  have h1 : ∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) =
      ∑ x ∈ Q.sites, (field ω' x ^ 2 + transverse ω' x ^ 2) :=
    Finset.sum_congr rfl fun x hx => by rw [(hs x hx).1, (hs x hx).2]
  have h2 : ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 =
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω' k ^ 2 :=
    Finset.sum_congr rfl fun k hk => by rw [hb k hk]
  rw [h1, h2]

theorem radius_le {Q : Birth.Geometry.Ival} {ω ω' : Disorder}
    (hs : ∀ x ∈ Q.sites, field ω' x = field ω x ∧ transverse ω' x = transverse ω x)
    (hb : ∀ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω' k ^ 2 ≤ bond ω k ^ 2) :
    Birth.Records.radius Q ω' ≤ Birth.Records.radius Q ω := by
  unfold Birth.Records.radius
  apply Real.sqrt_le_sqrt
  have h1 : ∑ x ∈ Q.sites, (field ω' x ^ 2 + transverse ω' x ^ 2) =
      ∑ x ∈ Q.sites, (field ω x ^ 2 + transverse ω x ^ 2) :=
    Finset.sum_congr rfl fun x hx => by rw [(hs x hx).1, (hs x hx).2]
  have h2 : ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω' k ^ 2 ≤
      ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 := Finset.sum_le_sum hb
  linarith

theorem radius_pos {Q : Birth.Geometry.Ival} {ω : Disorder} {x : ℤ} (hx : x ∈ Q.sites)
    (h : transverse ω x ≠ 0) : 0 < Birth.Records.radius Q ω := by
  unfold Birth.Records.radius
  apply Real.sqrt_pos.2
  have h0 : 0 < transverse ω x ^ 2 := by positivity
  have h1 : field ω x ^ 2 + transverse ω x ^ 2 ≤
      ∑ y ∈ Q.sites, (field ω y ^ 2 + transverse ω y ^ 2) :=
    Finset.single_le_sum (f := fun y => field ω y ^ 2 + transverse ω y ^ 2)
      (fun y _ => by positivity) hx
  have h2 : 0 ≤ ∑ k ∈ Finset.Icc (Q.lo - 1) Q.hi, bond ω k ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ field ω x ^ 2 := sq_nonneg _
  linarith

/-- **The gate test moves along equal spectra of the birth blocks and a smaller positive
threshold.** -/
theorem gapOK_transfer {L : ℕ} {W W' : I1WRun.WPar} {ω ω' : Disorder} {o : ℤ}
    {Z Z' : GState L} {q : PP.Iv × PP.Iv × PP.Iv} (h : I1WAgree.GapOK W ω o Z q)
    (hK : I1WRun.lam (birthOp W'.P Z' q.1 q.2.1) (clip L q.2.1) (clip L q.2.2) =
      I1WRun.lam (birthOp W.P Z q.1 q.2.1) (clip L q.2.1) (clip L q.2.2))
    (hpos : 0 < I1WRun.gB W' ω' o L Z'.st.k q.2.2)
    (hle : I1WRun.gB W' ω' o L Z'.st.k q.2.2 ≤ I1WRun.gB W ω o L Z.st.k q.2.2) :
    I1WAgree.GapOK W' ω' o Z' q := by
  refine ⟨hpos, fun y a a' hne => ?_⟩
  rw [hK]
  exact le_trans (by linarith) (h.2 y a a' hne)

/-! ## 2. Type I: the field `tests` of `RLT1Hyp'` -/

section T1
open QPT1Def QPT1Price QPT1PriceCount QPRLT1

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- The local sample of the input of a sample on `box e`. -/
abbrev locS (e : CD.Key) (ω : Disorder) : Disorder := ofBox e (QPT2Moment.sample (coords e) ω)

/-- **Lemma RL, values (iv), at the birth matrices of the births inside `Q`** (Type I). -/
def BirthOpT1 (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    RowWit F par' γ L e r ω H μ j → ∀ k, ∀ q ∈ I1OpRun.birthsAt (decH r.1) k,
      (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2).sites ⊆ resBox e →
        birthOp (F.Pr γ (locS e ω))
            (FC.wPassC par' (WT F par' γ (locS e ω))
              (runT F par' γ L (locS e ω) (maskL e r) (decH r.1) k)) q.1 q.2.1 =
          birthOp (F.Pr γ ω) (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)) q.1 q.2.1

theorem mem_H_of_decH {e : CD.Key} {r : RowKey} {H : I1Hist.Hist} {j : ℕ}
    (hk : locKey (Qiv e) (j + 1) H = r.1) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt (decH r.1) k) : q ∈ I1OpRun.birthsAt H k := by
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  refine I1TAdm.mem_birthsAt.2 ⟨β, ?_, hβk, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (QPRLT1.mem_decH_iff.1 hβ)
  rw [Finset.mem_toList, ← hk] at hc
  unfold locKey at hc
  obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.1 hc
  rw [decode_code]
  rw [List.mem_toFinset] at hβ'
  exact (List.mem_filter.1 (List.mem_filter.1 hβ').1).1

private theorem boxS_congr (bp : RP.BoxPar) {P P' : PX.Params} (ha : P.a = P'.a)
    (L k : ℕ) (S : PP.Iv) :
    I1WRun.boxS bp P 0 L k S = I1WRun.boxS bp P' 0 L k S := by
  unfold I1WRun.boxS RP.reach
  rw [ha]

theorem tests_of (hB : BirthOpT1 F par' γ) :
    ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
      RowWit F par' γ L e r ω H μ j →
      BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e := by
  intro L e r ω H μ j hW k q hq hbox
  have hc1 : (FC.wPassC par' (WT F par' γ (locS e ω))
      (runT F par' γ L (locS e ω) (maskL e r) (decH r.1) k)).st.k = k + 1 :=
    QPRLBox.clock_runT F par' γ L _ _ _ k
  have hc2 : (FC.wPassC par' (WT F par' γ ω) (runT F par' γ L ω μ H k)).st.k = k + 1 :=
    QPRLBox.clock_runT F par' γ L _ _ _ k
  have he := boxS_congr F.bp (P := F.Pr γ (locS e ω)) (P' := F.Pr γ ω) rfl L (k + 1) q.2.2
  rw [hc1, he] at hbox
  have hbox' : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2).sites ⊆ resBox e := hbox
  have hqH := mem_H_of_decH hW.2.2.2.2.2.1 hq
  have hG := hW.2.2.2.1 k q hqH (by rw [hc2]; exact hbox')
  -- the two thresholds are equal: the samples agree on `box e`
  have hbe := blockEq_ofBox e ω
  set Qb := I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2 with hQb
  have hlo : Qb.lo ∈ Qb.sites := by
    simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]; omega
  have hhi : Qb.hi ∈ Qb.sites := by
    simp only [Birth.Geometry.Ival.sites, Birth.Geometry.Ival.hi, Finset.mem_Icc]; omega
  have hlo' := hbox' hlo
  have hhi' := hbox' hhi
  simp only [resBox, Finset.mem_Icc] at hlo' hhi'
  have hrad : Birth.Records.radius Qb (locS e ω) = Birth.Records.radius Qb ω := by
    refine radius_eq (fun x hx => ?_) (fun k' hk' => ?_)
    · obtain ⟨e1, e2, -⟩ := hbe x (resBox_subset_box e (hbox' hx))
      exact ⟨e1.symm, e2.symm⟩
    · have hk'' : k' ∈ CD.box e := by
        simp only [Finset.mem_Icc] at hk'
        simp only [CD.box, Finset.mem_Icc]
        omega
      exact (hbe k' hk'').2.2.symm
  have hgB : I1WRun.gB (WT F par' γ (locS e ω)) (locS e ω) 0 L (k + 1) q.2.2 =
      I1WRun.gB (WT F par' γ ω) ω 0 L (k + 1) q.2.2 := by
    show RP.rad (locS e ω) (I1WRun.boxS F.bp (F.Pr γ (locS e ω)) 0 L (k + 1) q.2.2) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2 =
      RP.rad ω Qb * (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) / 2
    unfold RP.rad
    rw [he, hrad]
  refine gapOK_transfer hG (congrArg (fun A => I1WRun.lam A (clip L q.2.1) (clip L q.2.2))
    (hB L e r ω H μ j hW k q hq hbox')) ?_ ?_
  · rw [hc1, hgB, ← hc2]
    exact hG.1
  · rw [hc1, hc2, hgB]

end T1

/-! ## 3. Type II: the field `tests_loc` of `RLT2Hyp` -/

section T2
open QPT2Cat QPT2RL QPT2Cover QPRLT2

variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **The spectra form** (as upstream's `QPRLVGate.GateLocT1.lam` for Type I): the spectra of the
birth blocks agree. -/
def LamT2 (T : T2Par) (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
        locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
          I1WRun.lam (birthOp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
              (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
                (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k)) q.1 q.2.1)
              (clip L q.2.1) (clip L q.2.2) =
            I1WRun.lam (birthOp (wpar T F γ ω).P
              (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)) q.1 q.2.1)
              (clip L q.2.1) (clip L q.2.2)

theorem mem_full_of_loc {L : ℕ} {ω : Disorder} {j : ℕ} {e : CD.Key} {c : T2Class}
    (hc : LocData F γ L ω j e c) {k : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt c.hist k) :
    ∃ β ∈ FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j, β.k = k ∧
      q = (β.C, β.B, β.S) := by
  obtain ⟨β, hβ, hβk, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  rw [hc.1] at hβ
  exact ⟨β, (List.mem_filter.1 hβ).1, hβk, rfl⟩

private theorem boxS_wpar (T : T2Par) (F : RuleFam) (γ : ℝ) (ω ω' : Disorder)
    (L k : ℕ) (S : PP.Iv) :
    I1WRun.boxS F.bp (wpar T F γ ω').P 0 L k S =
      I1WRun.boxS F.bp (F.Pr γ ω) 0 L k S :=
  boxS_congr F.bp (P := (wpar T F γ ω').P) (P' := F.Pr γ ω) rfl L k S

private theorem gB_wpar (T : T2Par) (F : RuleFam) (γ : ℝ) (ω ω' : Disorder)
    (L k : ℕ) (S : PP.Iv) :
    I1WRun.gB (wpar T F γ ω') ω' 0 L k S =
      RP.rad ω' (I1WRun.boxS F.bp (F.Pr γ ω) 0 L k S) *
        (F.P γ).ε ^ (F.bp.κB * (F.P γ).a k) / 2 := by
  change RP.rad ω' (I1WRun.boxS F.bp (wpar T F γ ω').P 0 L k S) *
    (F.P γ).ε ^ (F.bp.κB * (F.P γ).a k) / 2 = _
  rw [boxS_wpar T F γ ω]

theorem tests_loc_of {C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (hB : LamT2 T F γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
          locBox T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) c ω k q ⊆ Qu (key F γ ω L j i) →
            I1WAgree.GapOK (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
              (ext (QuC (key F γ ω L j i)) ω) 0
              (FC.wPassC T.fp (wpar T F γ (ext (QuC (key F γ ω L j i)) ω))
                (frun T F γ L (Qu (key F γ ω L j i)) c (ext (QuC (key F γ ω L j i)) ω) k)) q := by
  intro L ω j i t hf c hc k q hq hbox
  have hu : AJGood.UnitBox ω := hf.1
  set Q := Qu (key F γ ω L j i) with hQdef
  set S := QuC (key F γ ω L j i) with hSdef
  have hQS : Q ⊆ S := Qu_subset_QuC _
  obtain ⟨β, hβ, hβk, hqβ⟩ := mem_full_of_loc hc hq
  have hqF : q ∈ I1OpRun.birthsAt (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k :=
    I1TAdm.mem_birthsAt.2 ⟨β, hβ, hβk, hqβ⟩
  have hNR : ∀ i' < j, I1JPass.NoRef (RT.withRq F.bp (F.P γ) ω 0)
      (FC.rXY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) i').1.st :=
    fun i' hi' => FC.noRefRun_of h F.bp ω hu (F.plus L) (F.D L) j i' hi'
  -- the gate of the actual birth in the formal run at the full data
  have hG : I1WAgree.GapOK (wpar T F γ ω) ω 0
      (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)) q :=
    QPT1Cover.gapOK_hA F.bp (F.plus L) (F.D L) θ0 K (h.hypY hu) h.small_θ h.compat j T.ϑ hϑ hτ
      h.valid.ε_pos T.fp hNR k q hqF
  -- a hard site of the box (admissibility (A3) of the actual history)
  have hAdm := PX.GF.admC_rule F.bp (F.plus L) (F.D L) θ0 K (h.hypY hu) h.small_θ h.compat j T.ϑ
    hϑ hτ h.valid.ε_pos T.fp hNR
  have hhard := (hAdm.recs β hβ).hard
  -- the clocks
  have hc1 : (FC.wPassC T.fp (wpar T F γ (ext S ω)) (frun T F γ L Q c (ext S ω) k)).st.k = k + 1 := by
    have := QPRLBox.clock_wRunC T.fp (wpar T F γ (ext S ω)) (F.D L) (ext S ω) 0
      (FC.fstartY (wpar T F γ (ext S ω)).P (F.n γ) (maskFn Q c) (ext S ω) 0 L (F.plus L))
      I1Geom.reg0 c.hist k
    have h1 : (FC.fstartY (wpar T F γ (ext S ω)).P (F.n γ) (maskFn Q c) (ext S ω) 0 L
      (F.plus L)).st.k = 1 := rfl
    show (frun T F γ L Q c (ext S ω) k).Y.st.k = k + 1
    unfold frun FC.wRunPC
    omega
  have hc2 : (FC.wPassC T.fp (wpar T F γ ω) (fullRun T F γ L ω j k)).st.k = k + 1 := by
    have := QPRLBox.clock_wRunC T.fp (wpar T F γ ω) (F.D L) ω 0
      (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L (F.plus L))
      I1Geom.reg0 (FC.rHY F.bp (F.P γ) F.par (F.n γ) ω 0 (F.plus L) (F.D L) j) k
    have h1 : (FC.fstartY (wpar T F γ ω).P (F.n γ) (SB.mask (F.n γ) ω) ω 0 L
      (F.plus L)).st.k = 1 := rfl
    show (fullRun T F γ L ω j k).Y.st.k = k + 1
    unfold fullRun FC.wRunPC
    omega
  set Qb := I1WRun.boxS F.bp (F.Pr γ ω) 0 L (k + 1) q.2.2 with hQb
  have hbox' : Qb.sites ⊆ Q := by
    have := hbox
    unfold locBox at this
    rw [hc1, boxS_wpar T F γ ω] at this
    exact this
  have hbe := blockEq_ext S ω
  -- the local threshold is at most the full one
  have hrad : Birth.Records.radius Qb (ext S ω) ≤ Birth.Records.radius Qb ω := by
    refine radius_le (fun x hx => ?_) (fun k' _ => ?_)
    · obtain ⟨e1, e2, -⟩ := hbe x (hQS (hbox' hx))
      exact ⟨e1.symm, e2.symm⟩
    · by_cases hk' : k' ∈ S
      · rw [(hbe k' hk').2.2]
      · have e0 : bond (ext S ω) k' = 0 := by
          rw [ext_apply]
          simp only [bond, hk', ↓reduceIte]
        rw [e0, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
  -- the local threshold is positive: a hard site of the box lies in `Q`
  have hpos_rad : 0 < Birth.Records.radius Qb (ext S ω) := by
    have hh : ∃ x ∈ Qb.sites, F.bp.τ0 ≤ |transverse ω x| := by
      have e1 : (1 : ℕ) + β.k = k + 1 := by omega
      have h2 := hhard
      simp only [FH.hardRule, decide_eq_true_eq, e1] at h2
      have hq22 : q.2.2 = β.S := by rw [hqβ]
      rw [hQb, hq22]
      exact h2
    obtain ⟨x, hx, hxτ⟩ := hh
    refine radius_pos hx ?_
    rw [← (hbe x (hQS (hbox' hx))).2.1]
    intro h0
    rw [h0, abs_zero] at hxτ
    exact (not_le_of_gt hτ) hxτ
  have hε := h.valid.ε_pos
  have hεp : 0 < (F.P γ).ε ^ (F.bp.κB * (F.P γ).a (k + 1)) := Real.rpow_pos_of_pos hε _
  refine gapOK_transfer hG (hB L ω j i t hf c hc k q hq hbox) ?_ ?_
  · rw [hc1, gB_wpar T F γ ω]
    unfold RP.rad
    exact half_pos (mul_pos hpos_rad hεp)
  · rw [hc1, hc2, gB_wpar T F γ ω, gB_wpar T F γ ω]
    unfold RP.rad
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrad hεp.le) (by norm_num)

end T2

end QURLGate
