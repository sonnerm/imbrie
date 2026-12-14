import imbrie.FCRun
import imbrie.I1WRun

/-! # QFGeoSumPass · the pending norms of the completed pass are summable (probe `geo-r2-sum`, part (c))

QA workflow, geo, round 2 (Sonnet worker `geo-r2-sum`). New file; no existing file edited.

The pending ledger of the completed pass `PX.FC.wstateZ P X π lng` has index type
`(X.pend.idx ⊕ ({i // i ∈ sel} ⊕ RWord ⊕ QWord)) ⊕ ZWord`. The words of every length `m` are
`coef · ad_{Â_{t_m}} ⋯ ad_{Â_{t_1}} F_0` with the shells `t_i` in the FINITE set `accSet`, so
`‖word‖ ≤ ‖F_0‖ · (2^m / m!) · ∏ ‖Â_{t_i}‖` (`norm_nest_le`, `coef_le`) and the series over all words is
dominated by `(Σ_seeds ‖F_0‖) · Σ_m (2 Σ_{t ∈ acc} ‖Â_t‖)^m / m!`, an exponential series. The seeds of residual and
zero-seed words lie in the finite set `sel`; the seeds of `QWord`s are the old pending records, summable by hypothesis.
No smallness and no norm bound on `Â` is needed: only the finiteness of `accSet`.

**Headline** `summable_pend_wstateZ`, `summable_pend_wPassC`: `Summable ‖pend‖` of the pass state from `Summable ‖pend‖`
of the input state, for every primitives `π`, every refusal predicate `lng`. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Finset

namespace QFGeoSumPass

open MBL PX PX.FC

variable {L : ℕ} (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

/-- Shell tuples of every length. -/
abbrev KK : Type := Σ m : ℕ, (Fin m → AccIx P X π lng)

/-- The norm majorant of a shell tuple. -/
def bfun (k : KK P X π lng) : ℝ :=
  2 ^ k.1 / k.1.factorial * ∏ i, ‖I1WPass.Ahat P X π (k.2 i).1.1 (k.2 i).1.2‖

theorem bfun_nonneg (k : KK P X π lng) : 0 ≤ bfun P X π lng k := by
  unfold bfun
  have := prod_nonneg fun i (_ : i ∈ univ) => norm_nonneg (I1WPass.Ahat P X π (k.2 i).1.1 (k.2 i).1.2)
  positivity

/-- `Σ_m (2a)^m / m!`: the series of the bounds converges, `accSet` being finite. -/
theorem summable_bfun : Summable (bfun P X π lng) := by
  refine (summable_sigma_of_nonneg (bfun_nonneg P X π lng)).2 ⟨fun m => Summable.of_finite, ?_⟩
  set a := ∑ x : AccIx P X π lng, ‖I1WPass.Ahat P X π x.1.1 x.1.2‖
  have e : ∀ m : ℕ, ∑' ws : Fin m → AccIx P X π lng, bfun P X π lng ⟨m, ws⟩ = (2 * a) ^ m / m.factorial := by
    intro m
    rw [tsum_fintype]
    unfold bfun
    simp only
    rw [← Finset.mul_sum]
    have : ∑ ws : Fin m → AccIx P X π lng, ∏ i, ‖I1WPass.Ahat P X π (ws i).1.1 (ws i).1.2‖ = a ^ m := by
      rw [← Fintype.prod_sum (fun (_ : Fin m) (x : AccIx P X π lng) => ‖I1WPass.Ahat P X π x.1.1 x.1.2‖)]
      simp [a]
    rw [this, mul_pow]; ring
  simp only [e]
  exact Real.summable_pow_div_factorial _

/-- **The norm of a nested bracket.** -/
theorem norm_nest_le : ∀ (m : ℕ) (w : Fin m → AccIx P X π lng) (F : Op L),
    ‖nest P X π lng F w‖ ≤ 2 ^ m * (∏ i, ‖I1WPass.Ahat P X π (w i).1.1 (w i).1.2‖) * ‖F‖ := by
  intro m
  induction m with
  | zero => intro w F; simp [nest]
  | succ m ih =>
    intro w F
    have e : nest P X π lng F w =
        nest P X π lng (comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F) (fun i => w i.succ) := by
      unfold nest
      rw [List.ofFn_succ]
      rfl
    rw [e, Fin.prod_univ_succ]
    refine (ih _ _).trans ?_
    have h := NormR.norm_comm_le' (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F
    have hp : 0 ≤ ∏ i : Fin m, ‖I1WPass.Ahat P X π (w i.succ).1.1 (w i.succ).1.2‖ :=
      prod_nonneg fun _ _ => norm_nonneg _
    calc 2 ^ m * (∏ i : Fin m, ‖I1WPass.Ahat P X π (w i.succ).1.1 (w i.succ).1.2‖) *
          ‖comm (I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2) F‖
        ≤ 2 ^ m * (∏ i : Fin m, ‖I1WPass.Ahat P X π (w i.succ).1.1 (w i.succ).1.2‖) *
          (2 * ‖I1WPass.Ahat P X π (w 0).1.1 (w 0).1.2‖ * ‖F‖) := by gcongr
      _ = _ := by ring

/-- A coefficient `c ∈ [0, 1/m!]` times a nested bracket. -/
theorem norm_smul_nest_le {m : ℕ} (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / m.factorial) (F : Op L)
    (ws : Fin m → AccIx P X π lng) :
    ‖(c : ℂ) • nest P X π lng F ws‖ ≤ ‖F‖ * bfun P X π lng ⟨m, ws⟩ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
  have hn := norm_nest_le P X π lng m ws F
  have hp : 0 ≤ ∏ i, ‖I1WPass.Ahat P X π (ws i).1.1 (ws i).1.2‖ := prod_nonneg fun _ _ => norm_nonneg _
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  calc c * ‖nest P X π lng F ws‖
      ≤ (1 / m.factorial) * (2 ^ m * (∏ i, ‖I1WPass.Ahat P X π (ws i).1.1 (ws i).1.2‖) * ‖F‖) :=
        mul_le_mul hc hn (norm_nonneg _) (by positivity)
    _ = ‖F‖ * bfun P X π lng ⟨m, ws⟩ := by
        unfold bfun; simp only; field_simp

theorem coef_le (s : Seed P X π lng) (m : ℕ) : 0 ≤ coef P X π lng s m ∧ coef P X π lng s m ≤ 1 / m.factorial := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hf1 : (m.factorial : ℝ) ≤ (m + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have hf2 : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> simp only [coef]
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨by positivity, le_rfl⟩
  · refine ⟨by positivity, ?_⟩
    rw [hf2, div_le_div_iff₀ (by positivity) hf]
    nlinarith
  · refine ⟨by positivity, ?_⟩
    exact one_div_le_one_div_of_le hf hf1
  · exact ⟨by positivity, le_rfl⟩

theorem zCoef_le (w : ZWord P X π lng) : 0 ≤ zCoef P X π lng w ∧ zCoef P X π lng w ≤ 1 / w.1.factorial := by
  have hf : (0 : ℝ) < w.1.factorial := by exact_mod_cast w.1.factorial_pos
  have hf1 : (w.1.factorial : ℝ) ≤ (w.1 + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ w.1)
  unfold zCoef
  split_ifs
  · exact ⟨by positivity, le_rfl⟩
  · exact ⟨by positivity, one_div_le_one_div_of_le hf hf1⟩

/-- **Domination by a product family.** -/
theorem summable_of_inj {β ι : Type} (h : ι → ℝ) (hh0 : ∀ i, 0 ≤ h i) (hh : Summable h)
    (g : β → ι × KK P X π lng) (hg : Function.Injective g) (f : β → ℝ) (hf0 : ∀ b, 0 ≤ f b)
    (hf : ∀ b, f b ≤ h (g b).1 * bfun P X π lng (g b).2) : Summable f := by
  have S := Summable.mul_of_nonneg hh (summable_bfun P X π lng) hh0 (bfun_nonneg P X π lng)
  have S' : Summable fun b => h (g b).1 * bfun P X π lng (g b).2 := S.comp_injective hg
  exact Summable.of_nonneg_of_le hf0 hf S'

/-! ### The three families of new records -/

/-- Seeds of residual words lie in the finite set `sel`. -/
abbrev Seed' : Type := {s : Seed P X π lng // s.1.1 ∈ Weak.sel P X}

instance : Finite (Seed' P X π lng) :=
  Finite.of_injective (fun s : Seed' P X π lng => ((⟨s.1.1.1, s.2⟩ : {i // i ∈ Weak.sel P X}), s.1.1.2))
    (fun s s' h => by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext (Prod.ext h.1 h.2)))

instance : Finite (ZSeed P X π lng) :=
  Finite.of_injective (fun s : ZSeed P X π lng => (⟨s.1, s.2.1⟩ : {i // i ∈ Weak.sel P X}))
    (fun s s' h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h)

/-- The shell tuple of a word of the three types is read off the sigma. -/
theorem sigma_inj_aux {α : Type} {m m' : ℕ} {ws : Fin m → AccIx P X π lng} {ws' : Fin m' → AccIx P X π lng}
    {s s' : α} (h : (s, (⟨m, ws⟩ : KK P X π lng)) = (s', (⟨m', ws'⟩ : KK P X π lng))) :
    s = s' ∧ m = m' ∧ HEq ws ws' := by
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

def gR (w : RWord P X π lng) : Seed' P X π lng × KK P X π lng :=
  (⟨w.1.2.1.1, rword_sel P X π lng w⟩, ⟨w.1.1, w.1.2.1.2⟩)

theorem gR_inj : Function.Injective (gR P X π lng) := by
  rintro ⟨⟨m, ⟨⟨s, ws⟩, h1⟩⟩, hk⟩ ⟨⟨m', ⟨⟨s', ws'⟩, h1'⟩⟩, hk'⟩ h
  obtain ⟨hs, hm, hw⟩ := sigma_inj_aux P X π lng h
  have hs' : s = s' := congrArg Subtype.val hs
  subst hs'
  subst hm
  have := eq_of_heq hw
  subst this
  rfl

def gZ (w : ZWord P X π lng) : ZSeed P X π lng × KK P X π lng :=
  (w.2.1.1, ⟨w.1, w.2.1.2⟩)

theorem gZ_inj : Function.Injective (gZ P X π lng) := by
  rintro ⟨m, ⟨⟨s, ws⟩, h1⟩⟩ ⟨m', ⟨⟨s', ws'⟩, h1'⟩⟩ h
  obtain ⟨hs, hm, hw⟩ := sigma_inj_aux P X π lng h
  subst hs
  subst hm
  have := eq_of_heq hw
  subst this
  rfl

def gQ (w : QWord P X π lng) : X.pend.idx × KK P X π lng :=
  (w.2.1.1, ⟨w.1, w.2.1.2⟩)

theorem gQ_inj : Function.Injective (gQ P X π lng) := by
  rintro ⟨m, ⟨⟨s, ws⟩, h1⟩⟩ ⟨m', ⟨⟨s', ws'⟩, h1'⟩⟩ h
  obtain ⟨hs, hm, hw⟩ := sigma_inj_aux P X π lng h
  subst hs
  subst hm
  have := eq_of_heq hw
  subst this
  rfl

/-- **Residual and long words.** -/
theorem summable_rw : Summable fun w : RWord P X π lng => ‖(rwRec P X π lng w).op‖ := by
  refine summable_of_inj P X π lng (fun s : Seed' P X π lng => ‖sOp P X π lng s.1‖)
    (fun _ => norm_nonneg _) Summable.of_finite (gR P X π lng) (gR_inj P X π lng) _
    (fun _ => norm_nonneg _) (fun w => ?_)
  obtain ⟨⟨m, ⟨⟨s, ws⟩, h1⟩⟩, hk⟩ := w
  obtain ⟨c0, c1⟩ := coef_le P X π lng s m
  exact norm_smul_nest_le P X π lng _ c0 c1 _ ws

/-- **Zero-seed words.** -/
theorem summable_zw : Summable fun w : ZWord P X π lng => ‖(zRec P X π lng w).op‖ := by
  refine summable_of_inj P X π lng (fun s : ZSeed P X π lng => ‖R P X π lng s.1‖)
    (fun _ => norm_nonneg _) Summable.of_finite (gZ P X π lng) (gZ_inj P X π lng) _
    (fun _ => norm_nonneg _) (fun w => ?_)
  obtain ⟨c0, c1⟩ := zCoef_le P X π lng w
  exact norm_smul_nest_le P X π lng _ c0 c1 _ w.2.1.2

/-- **Words on an old pending record.** -/
theorem summable_qw (hX : Summable fun q => ‖(X.pend.entry q).op‖) :
    Summable fun w : QWord P X π lng => ‖(qRec P X π lng w).op‖ := by
  refine summable_of_inj P X π lng (fun q : X.pend.idx => ‖(X.pend.entry q).op‖)
    (fun _ => norm_nonneg _) hX (gQ P X π lng) (gQ_inj P X π lng) _
    (fun _ => norm_nonneg _) (fun w => ?_)
  have hf : (0 : ℝ) < w.1.factorial := by exact_mod_cast w.1.factorial_pos
  exact norm_smul_nest_le P X π lng _ (by positivity) le_rfl _ w.2.1.2

/-- **(c) The pending norms of the completed pass are summable** if those of its input are. -/
theorem summable_pend_wstateZ (hX : Summable fun q => ‖(X.pend.entry q).op‖) :
    Summable fun q => ‖((wstateZ P X π lng).pend.entry q).op‖ := by
  have hold : Summable fun q : X.pend.idx => ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inl q))).op‖ := hX
  have hsel : Summable fun i : {i // i ∈ Weak.sel P X} =>
      ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inr (Sum.inl i)))).op‖ := Summable.of_finite
  have hrw : Summable fun w : RWord P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inr (Sum.inr (Sum.inl w))))).op‖ := summable_rw P X π lng
  have hqw : Summable fun w : QWord P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inr (Sum.inr (Sum.inr w))))).op‖ := summable_qw P X π lng hX
  have hrq : Summable fun n : RWord P X π lng ⊕ QWord P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inr (Sum.inr n)))).op‖ :=
    Summable.sum (f := fun n : RWord P X π lng ⊕ QWord P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inr (Sum.inr n)))).op‖) hrw hqw
  have hnew : Summable fun n : NewIdx P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inr n))).op‖ :=
    Summable.sum (f := fun n : NewIdx P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl (Sum.inr n))).op‖) hsel hrq
  have h1 : Summable fun q : X.pend.idx ⊕ NewIdx P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl q)).op‖ :=
    Summable.sum (f := fun q : X.pend.idx ⊕ NewIdx P X π lng =>
      ‖((pendWZ P X π lng).entry (Sum.inl q)).op‖) hold hnew
  have hz : Summable fun z : ZWord P X π lng => ‖((pendWZ P X π lng).entry (Sum.inr z)).op‖ :=
    summable_zw P X π lng
  exact Summable.sum (f := fun q : (X.pend.idx ⊕ NewIdx P X π lng) ⊕ ZWord P X π lng =>
    ‖((pendWZ P X π lng).entry q).op‖) h1 hz

end QFGeoSumPass

namespace QFGeoSumPass

open PX.FC I1WRun

/-- **(c) for the completed pass of the formal run**: `wPassC par W x`. -/
theorem summable_pend_wPassC {L : ℕ} (par : I1FRun.Params) (W : WPar) (x : WSt L)
    (hX : Summable fun q => ‖(x.Y.st.pend.entry q).op‖) :
    Summable fun q => ‖((wPassC par W x).st.pend.entry q).op‖ :=
  summable_pend_wstateZ W.P x.Y.st _ _ hX

end QFGeoSumPass
