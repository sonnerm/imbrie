import imbrie.QPDRSplit
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPT2Moment

/-! # QPDRCert · DR for a Type II class: the derivative step `dominance` (package DR)

Round QA, package DR; log `QP_DR_log.md`. Paper source: CP2-P §6.1, §6.3 (weighted row dominance
(6.1) in each Hölder group); DR (8.3), (8.6), (10.1)–(10.4); KC (3.3)–(3.10).

**The model** (as in `QPDRSplit`, now for a group of rows). In a Hölder group `U` with pivot blocks
`b : coords → Option row`, each row `v` splits as `F_v = Λ_v + G_v`:
* `Λ_v` homogeneous of degree one under the dilation of its own block and unchanged by the
  dilation of the other blocks of the group (`hom`), with gap `g'_v` per unit of the block's sup
  norm (`gap`): the birth eigenvalue difference of the pivot core (radial pivot, DR §10), or the bare
  term `±2 h_j` (ordinary pivot, DR (8.3));
* `G_v = F_v − Λ_v` with radial coordinate increments at most `β_v(c)` along every pivot coordinate
  `c` (`lip`): on the own block DR (10.1) / (8.3), on the other blocks the upper and lower entries
  DR (8.6) / (8.4).

**Proved:** `rowsExpandOn_of_split`: the group's rows dominate in increment form
(`SMRows.RowsExpandOn`) with diagonal `g'_v − Σ_{c ∈ block v} β_v(c)` and off-diagonal entries
`α_vk = Σ_{c ∈ block k} β_v(c)`. `dominance_of_split`: the field `Cert.dominance` of a T2B class from
a `ClassSplit` (the split of every row + the weighted smallness of the upper entries, CP2-P §6.3).
`cert_of_split`: `Cert` from the split and the non-derivative checks. `q_le` (proved for every class
of `toCert`).

**T2C** (`QPT2Code.RestHyp.cert`): `cert_of_kept` gives exactly that field for `recs X` from the
property `KeptRowsDR` of the expansion `X` (per record: certificate data, the counts, measurability,
slope floors, and the `ClassSplit` of its kept rows). -/

set_option autoImplicit false

noncomputable section
open Finset

namespace QPDR
open ImbrieModel ImbrieModel.SLRows ImbrieModel.SMRows

/-! ## The group lemma -/

section Group
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]

/-- The total rate of row `v`'s remainder over the block of `k`. -/
def blk (b : κ → Option ι) (β : ι → κ → ℝ) (v k : ι) : ℝ :=
  ∑ c ∈ univ.filter (fun c => b c = some k), β v c

/-- The dilation factors of a joint block dilation. -/
def fac (b : κ → Option ι) (u : ι → ℝ) (c : κ) : ℝ :=
  match b c with
  | some w => u w
  | none => 1

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem dilB_eq_rdil (b : κ → Option ι) (u : ι → ℝ) (x : κ → ℝ) :
    dilB b u x = rdil (fac b u) x := by
  funext c
  unfold dilB rdil fac
  cases b c <;> simp

/-- The pivot coordinates. -/
def piv (b : κ → Option ι) : Finset κ := univ.filter fun c => (b c).isSome

/-- **Weighted row dominance from DR's split** (CP2-P (6.1) via §6.3; DR (8.3), (8.6), (10.1)). -/
theorem rowsExpandOn_of_split (b : κ → Option ι) (U : Finset ι) (D : Set (κ → ℝ))
    (F : (κ → ℝ) → ι → ℝ) (A : κ → Set ℝ) (hD : D ⊆ Prod A) (Λ : ι → (κ → ℝ) → ℝ)
    (g g' : ι → ℝ) (β : ι → κ → ℝ) (hblk : ∀ c i, b c = some i → i ∈ U)
    (hom : ∀ v ∈ U, ∀ x ∈ D, ∀ u : ι → ℝ, (∀ w, 0 < u w) → dilB b u x ∈ D →
      Λ v (dilB b u x) = u v * Λ v x)
    (gap : ∀ v ∈ U, ∀ x ∈ D, ∀ N, IsNorm b x v N → g' v * N ≤ |Λ v x|)
    (hβ : ∀ v c, 0 ≤ β v c)
    (lip : ∀ v ∈ U, RadLip (Prod A) (piv b) (fun x => F x v - Λ v x) (β v))
    (hg : ∀ v ∈ U, g v ≤ g' v - blk b β v v) :
    RowsExpandOn b U D F g (blk b β) := by
  intro x hx u hu hux N hN v hv
  have hN0 : ∀ k ∈ U, 0 ≤ N k := fun k hk => by
    obtain ⟨-, j, -, hj⟩ := hN k hk; rw [← hj]; exact abs_nonneg _
  -- the remainder
  have hW := hD hx
  have hW' := hD hux
  rw [dilB_eq_rdil] at hW'
  have hfac : ∀ c, 0 < fac b u c := fun c => by unfold fac; cases b c <;> simp [hu]
  have hoff : ∀ c, c ∉ piv b → fac b u c = 1 := fun c hc => by
    unfold fac
    cases h : b c with
    | none => rfl
    | some w => exact absurd (by simp [piv, h]) hc
  have hG := incr_le A (piv b) (fun x => F x v - Λ v x) (β v) (lip v hv) (fac b u) hfac hoff hW hW'
  rw [← dilB_eq_rdil] at hG
  -- regroup the sum by blocks
  have hsum : ∑ c ∈ piv b, β v c * |fac b u c - 1| * |x c| ≤
      ∑ k ∈ U, blk b β v k * (|u k - 1| * N k) := by
    have hmaps : ∀ c ∈ piv b, b c ∈ U.image some := by
      intro c hc
      have hc' : (b c).isSome := (Finset.mem_filter.mp hc).2
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hc'
      rw [hi]; exact mem_image_of_mem _ (hblk c i hi)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_image (fun _ _ _ _ h => Option.some_injective _ h)]
    refine Finset.sum_le_sum fun k hk => ?_
    unfold blk
    rw [Finset.sum_mul]
    have hsub : (piv b).filter (fun c => b c = some k) = univ.filter (fun c => b c = some k) := by
      ext c
      simp only [piv, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; simp [h]
    rw [hsub]
    refine Finset.sum_le_sum fun c hc => ?_
    have hck : b c = some k := (mem_filter.mp hc).2
    have hfc : fac b u c = u k := by unfold fac; rw [hck]
    rw [hfc]
    have := (hN k hk).1 c hck
    calc β v c * |u k - 1| * |x c| ≤ β v c * |u k - 1| * N k :=
          mul_le_mul_of_nonneg_left this (mul_nonneg (hβ v c) (abs_nonneg _))
      _ = β v c * (|u k - 1| * N k) := by ring
  rw [← Finset.add_sum_erase _ _ hv] at hsum
  -- the leading part
  have hL : |Λ v (dilB b u x) - Λ v x| = |u v - 1| * |Λ v x| := by
    rw [hom v hv x hx u hu hux, ← abs_mul]; congr 1; ring
  have hgap := mul_le_mul_of_nonneg_left (gap v hv x hx (N v) (hN v hv)) (abs_nonneg (u v - 1))
  have tri : |Λ v (dilB b u x) - Λ v x| ≤ |F (dilB b u x) v - F x v| +
      |(F (dilB b u x) v - Λ v (dilB b u x)) - (F x v - Λ v x)| := by
    have e : Λ v (dilB b u x) - Λ v x = (F (dilB b u x) v - F x v) -
        ((F (dilB b u x) v - Λ v (dilB b u x)) - (F x v - Λ v x)) := by ring
    rw [e]; exact abs_sub _ _
  have hgv := mul_le_mul_of_nonneg_right (hg v hv)
    (mul_nonneg (abs_nonneg (u v - 1)) (hN0 v hv))
  have hG' : |(F (dilB b u x) v - Λ v (dilB b u x)) - (F x v - Λ v x)| ≤
      blk b β v v * (|u v - 1| * N v) +
        ∑ k ∈ U.erase v, blk b β v k * (|u k - 1| * N k) := hG.trans hsum
  rw [mul_left_comm] at hgap
  rw [sub_mul] at hgv
  linarith

end Group

/-! ## A certified class from DR's split -/

namespace CertSplit
open QPT2Moment

/-- **DR's split of the rows of a T2B class** (CP2-P §6.1, §6.3): a product domain containing
`D_c`; per row a leading part `Λ_v` and gap `g'_v` on its group's pivot block, remainder rates `β_v`;
the blocks of group `j` belong to rows of `j`; and weights `w` making the upper entries small
(CP2-P §6.3: the weighted off-diagonal sum is at most `η_J` times the diagonal). -/
structure ClassSplit (c : CertClass) (K : Consts) where
  A : c.coords → Set ℝ
  hD : c.dom ⊆ Prod A
  Λ : Fin c.rows → (c.coords → ℝ) → ℝ
  g' : Fin c.rows → ℝ
  β : Fin c.rows → c.coords → ℝ
  w : Fin c.rows → ℝ
  hblk : ∀ j k i, c.pivot j k = some i → c.group i = j
  hom : ∀ v, ∀ x ∈ c.dom, ∀ u : Fin c.rows → ℝ, (∀ w, 0 < u w) →
    dilB (c.pivot (c.group v)) u x ∈ c.dom → Λ v (dilB (c.pivot (c.group v)) u x) = u v * Λ v x
  gap : ∀ v, ∀ x ∈ c.dom, ∀ N, IsNorm (c.pivot (c.group v)) x v N → g' v * N ≤ |Λ v x|
  β_nonneg : ∀ v k, 0 ≤ β v k
  /-- DR (8.3)/(10.1) on the own block, (8.4)/(8.6) on the other blocks of the group -/
  lip : ∀ v, RadLip (Prod A) (piv (c.pivot (c.group v))) (fun x => c.row v x - Λ v x) (β v)
  /-- the slope is the diagonal after the own-block remainder (DR (10.4)) -/
  slope_le : ∀ v, c.slope v ≤ g' v - blk (c.pivot (c.group v)) β v v
  w_pos : ∀ v, 0 < w v
  /-- CP2-P §6.3: the weighted upper entries -/
  weights : ∀ v, ∑ k ∈ (univ.filter (c.group · = c.group v)).erase v,
    blk (c.pivot (c.group v)) β v k * w k ≤ K.ηJ * (c.slope v * w v)

/-- **The derivative step `Cert.dominance` from DR's split.** -/
theorem dominance_of_split {c : CertClass} {K : Consts} (s : ClassSplit c K) :
    ∃ (w : Fin c.rows → ℝ) (α : Fin c.rows → Fin c.rows → ℝ),
      (∀ i, 0 < w i) ∧ (∀ v k, 0 ≤ α v k) ∧
      (∀ v, ∑ k ∈ (univ.filter (c.group · = c.group v)).erase v, α v k * w k ≤
        K.ηJ * (c.slope v * w v)) ∧
      ∀ j, RowsExpandOn (c.pivot j) (univ.filter (c.group · = j)) c.dom
        (fun x i => c.row i x) c.slope α := by
  refine ⟨s.w, fun v k => blk (c.pivot (c.group v)) s.β v k, s.w_pos,
    fun v k => Finset.sum_nonneg fun x _ => s.β_nonneg v x, s.weights, fun j => ?_⟩
  -- on group `j`, `c.group v = j`
  have key := rowsExpandOn_of_split (c.pivot j) (univ.filter (c.group · = j)) c.dom
    (fun x i => c.row i x) s.A s.hD s.Λ c.slope s.g' s.β
    (fun k i h => by simp [s.hblk j k i h])
    (fun v hv x hx u hu hux => by
      have hvj : c.group v = j := (mem_filter.mp hv).2
      have := s.hom v x hx u hu (hvj ▸ hux); rw [hvj] at this; exact this)
    (fun v hv x hx N hN => by
      have hvj : c.group v = j := (mem_filter.mp hv).2
      exact s.gap v x hx N (hvj ▸ hN))
    s.β_nonneg
    (fun v hv => by
      have hvj : c.group v = j := (mem_filter.mp hv).2
      have := s.lip v; rw [hvj] at this; exact this)
    (fun v hv => by
      have hvj : c.group v = j := (mem_filter.mp hv).2
      have := s.slope_le v; rw [hvj] at this; exact this)
  intro x hx u hu hux N hN v hv
  have hvj : c.group v = j := (mem_filter.mp hv).2
  have := key x hx u hu hux N hN v hv
  simp only [hvj] at this ⊢
  exact this

/-- **A certified class from DR's split and the non-derivative checks.** -/
theorem cert_of_split {c : CertClass} {K : Consts} {ε : ℝ} {n : ℕ} (s : ClassSplit c K)
    (meas_dom : MeasurableSet c.dom) (meas_row : ∀ i, Measurable (c.row i))
    (rows_le : (c.rows : ℝ) ≤ K.V * n) (q_le : (c.q : ℝ) ≤ K.V * n)
    (groups_pos : 0 < c.groups) (groups_le : c.groups ≤ K.GH)
    (coords_le : (c.coords.card : ℝ) ≤ K.Cκ * n)
    (pivot_ne : ∀ i, ∃ k, c.pivot (c.group i) k = some i)
    (tags_le : ((∑ i, c.tag i : ℕ) : ℝ) ≤ K.Csig * n)
    (dim_le : ∀ i, (c.dim i : ℝ) ≤ K.CR * max 1 (c.tag i : ℝ))
    (slope_ge : ∀ i, K.g0 * ε ^ (K.κB * c.tag i) ≤ c.slope i) : c.Cert K ε n :=
  ⟨meas_dom, meas_row, rows_le, q_le, groups_pos, groups_le, coords_le, pivot_ne, tags_le, dim_le,
    slope_ge, dominance_of_split s⟩

end CertSplit

/-! ## T2C: the field `cert` of `QPT2Code.RestHyp` -/

section T2C
open scoped Classical
open PX QPT2Cat QPT2Cover QPT2Code CertSplit

/-- `q_c = ⌊Vn⌋ ≤ Vn` for every class of `toCert` (`V ≥ 0`). -/
theorem q_le (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (S Q : Finset ℤ) (c : T2Class) (n : ℕ)
    (d : CertData S c.rows.length) (hV : 0 ≤ T.K.V) :
    ((toCert T F γ L S Q c n d).q : ℝ) ≤ (kOf T F γ).V * n :=
  Nat.floor_le (mul_nonneg hV (Nat.cast_nonneg n))

/-- **What the expansion's kept rows must satisfy for `cert`** (the property BX must supply, per
record of an actual capped shell): certificate data `d` (groups, pivot blocks, slopes, tags) for the
class `c = toClass p.2` on the sample box `QuC e` (mask box `Q = Qu e`) at the principal grade `n`, such that the class `toCert … d`
* has Borel `D_c` and kept rows `F_h = rowVal …` (CP2-P §6.6);
* has the counts (rows `≤ Vn`, groups in `[1, G_H]`, `|QuC e × 3| ≤ C_κ n`, tags `≤ C_Σ n`, pivot
  dimensions `≤ C_R max(1, m)`) and nonempty pivot blocks (CP2-P §6.1, KC (3.3)–(3.10));
* has slopes `≥ g_0 ε^{κ_B m}` (CP2-P (4.5), DR (10.4));
* and its kept rows split as DR says (`ClassSplit`: leading pivot term homogeneous on its block
  with gap `g'`, remainder rates `β` on the pivot coordinates, weighted smallness of the upper
  entries; DR (8.3), (8.4), (8.6), (10.1)). -/
def KeptRowsDR (T : T2Par) (F : QPRun.RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∃ d : CertData (QuC e) c.rows.length,
    MeasurableSet (toCert T F γ L (QuC e) (Qu e) c n d).dom ∧
    (∀ i, Measurable ((toCert T F γ L (QuC e) (Qu e) c n d).row i)) ∧
    ((toCert T F γ L (QuC e) (Qu e) c n d).rows : ℝ) ≤ (kOf T F γ).V * n ∧
    0 < d.groups ∧ d.groups ≤ (kOf T F γ).GH ∧
    ((toCert T F γ L (QuC e) (Qu e) c n d).coords.card : ℝ) ≤ (kOf T F γ).Cκ * n ∧
    (∀ i, ∃ k, d.pivot (d.group i) k = some i) ∧
    ((∑ i, d.tag i : ℕ) : ℝ) ≤ (kOf T F γ).Csig * n ∧
    (∀ i, ((toCert T F γ L (QuC e) (Qu e) c n d).dim i : ℝ) ≤ (kOf T F γ).CR * max 1 (d.tag i : ℝ)) ∧
    (∀ i, (kOf T F γ).g0 * (F.P γ).ε ^ ((kOf T F γ).κB * d.tag i) ≤ d.slope i) ∧
    Nonempty (ClassSplit (toCert T F γ L (QuC e) (Qu e) c n d) (kOf T F γ))

/-- The Y filter from `KeptRowsDR` (`q ≤ Vn` is proved, `V ≥ 0`). -/
theorem filt_of_kept {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hV : 0 ≤ T.K.V) (h : KeptRowsDR T F γ L e n c) : filt T F γ L e n c := by
  obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ⟨s⟩⟩ := h
  exact ⟨d, cert_of_split s h1 h2 h3 (q_le T F γ L (QuC e) (Qu e) c n d hV) h4 h5 h6 h7 h8 h9 h10⟩

/-- **The field `QPT2Code.RestHyp.cert` for `recs X`**, from the property `KeptRowsDR` of every
record of every actual capped shell. -/
theorem cert_of_kept (T : T2Par) {F : QPRun.RuleFam} {γ : ℝ} (X : ActualBX F γ) (hV : 0 ≤ T.K.V)
    (h : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        KeptRowsDR T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2)) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        filt T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2) :=
  fun L ω j i t hf p hp => filt_of_kept hV (h L ω j i t hf p hp)

end T2C
end QPDR
