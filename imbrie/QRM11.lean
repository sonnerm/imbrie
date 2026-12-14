import imbrie.QPSpineSel
import imbrie.QPRun
import imbrie.QPFRowII
import imbrie.SLRows
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPBXTCStopRule
import imbrie.QPGeoFzDef
import imbrie.QXFinal3
import imbrie.QPBXTCLinkF3

/-! # QRM11 · M11: a concrete leading-part provider and the first three conjuncts of `GeoOpenR(g)`

Round of 2026-12-09, prefix `QRM11`. Log: `QR_M11_log.md`. Work order: `QRM11_workorder.md`. New file; no
existing file edited.

**The provider `prov T F γ`** (computed from the run, no hand-given parameter):
* `afree L h s` = `spinSign (z_s) − spinSign (z'_s)` of the row's two labels `lab h.z h.I plus`,
  `lab h.z' h.I plus` at the site `s` (DR (8.3); `plus = F.plus L` is the roster of the run, constant along it:
  `QPFRowGen.runG_plus`, `FCStart.startStYm`). Off `[0, L)` (no label there) it is `2`.
* `lam L e c h b x` = the slice gap `λ^y_a − λ^y_{a'}` of the birth matrix of `b` (`RS.birthOp` at the state
  `zG` after the completed pass of clock `b.k` of the ROW's run at `x`, the run of `rowVal`), at the context
  `y` = the first label on `S ∖ B` and the inside labels `a`, `a'` of the two labels on `B` (Type I's `lamD`,
  `QUCore.lamD_own`), when `a ≠ a'`. Otherwise (the row does not separate `B`): the slice gap at a fixed pair of
  distinct inside labels, and `2 g_B` if `B` has no site in `Λ`. The branch is decided by `(L, h, b)` alone,
  never by `x`.

**Proved.**
* `freeCoefR` : `FreeCoefR (prov T F γ)` at every `T F γ L e n c` (`|afree| = 2` at every active site).
* `lamGap2` : `LamGap2 T F γ (prov T F γ)` at every `L e c`, for every `T` with `T.ϑ = T.fp.ϑ`, from the gap
  clause of `D_c^{gap}` (`QPGateL.gapC2_of_domGap`). Every branch of `lam` is a slice gap at distinct labels or
  `2 g_B` itself.
* `homRG_of_sliceHom` : `HomRG … (prov T F γ)` from the frozen leaf `SliceHomR`.
* `geoOpenRg_of` / `geoOpenR_of` : `QPSpine.GeoOpenRg` (`F3g`) / `GeoOpenR` (`F3`) at every geometry `G` and
  ledger `Ld` from `AllRec SliceHomR` and `AllRec FrozenRowsJD` at `prov`.
* `prov_cheap_free` (sanity, the cheap-construction check): `afree ≡ 2` also satisfies `FreeCoefR`, so the
  conjunct carries no content by itself; the content (the sign) is read by `FrozenRowsJD` (M12) only.
* `lam_own`, `ctxA_eq_of_safe`, `inA_ne_of_act`, `lab_eq_of_safe`: at a `safeK` pivot with an active site in
  `B ∩ Λ`, `lam` is the slice gap at the row's own inside labels and the context is common to both labels.
* `sliceHomR_of_split`: `SliceHomR` from the two sufficient leaves `SliceLocR` (W1a) and `SliceEqvR` (W1b).

**Frozen (FROZEN, not proved).** `SliceHomR`: at every safe core own block `(v, b)` of an admissible plan,
`clip L b.B` is nonempty, and every slice gap of the birth matrix of `b` in row `v`'s run is homogeneous of
degree one under the group's joint dilations on `D_c^{gap}` (both endpoints in `D_c^{gap}`). On paper: the
birth matrix reads only the coordinates of `Q_B = bbox b` (locality, RS (X8)) and the run is equivariant under
the dilation of those coordinates (W9 `SpecHomN`, radial cutoffs `r_Q ε^κ`). Optional sufficient split:
`SliceLocR` (does not read the other blocks of the group) and `SliceEqvR` (own-block equivariance from points of
`D_c^{gap}`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun

namespace QRM11
open QPFRow SLRows QPBXTCCertP QPBXTCCert QPT2Cat QPBXTCStop QPGeoFz

/-! ## 1. The provider -/

section Prov
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **The free coefficient** (DR (8.3)): `spinSign z_s − spinSign z'_s` of the two labels of the row at the site
`s` (the coefficient of the field `h_s` in `bareEnergy` of the two labels); `2` off `[0, L)`. -/
def afree (L : ℕ) (h : KRow) (s : ℤ) : ℝ :=
  if hs : 0 ≤ s ∧ s < (L : ℤ) then
    spinSign (lab h.z h.I (F.plus L) ⟨s.toNat, by omega⟩) -
      spinSign (lab h.z' h.I (F.plus L) ⟨s.toNat, by omega⟩)
  else 2

/-- The inside label of the first label of the row on the clipped quantum interval of `b`. -/
def inA (L : ℕ) (h : KRow) (b : PX.FH.BirthRec) : BHFibers.Inside (clip L b.B) :=
  (BHFibers.labels (clip L b.B) (lab h.z h.I (F.plus L))).1

/-- The inside label of the second label. -/
def inA' (L : ℕ) (h : KRow) (b : PX.FH.BirthRec) : BHFibers.Inside (clip L b.B) :=
  (BHFibers.labels (clip L b.B) (lab h.z' h.I (F.plus L))).1

/-- The context: the first label on `S ∖ B` (at a safe own block both labels agree there, `safeK` (iii)). -/
def ctxA (L : ℕ) (h : KRow) (b : PX.FH.BirthRec) : I1FEmb.Cfg (clip L b.S \ clip L b.B) :=
  I1FEmb.rs _ (lab h.z h.I (F.plus L))

/-- **A slice gap of the birth matrix of `b` in the row's run at `x`** (`λ^y_a − λ^y_{a'}`, the run of
`rowVal`: `QPFRow.runG_own_rowII`). -/
def sgap (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow) (b : PX.FH.BirthRec) (x : crd (QuC e) → ℝ)
    (y : I1FEmb.Cfg (clip L b.S \ clip L b.B)) (a a' : BHFibers.Inside (clip L b.B)) : ℝ :=
  I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B)
      (clip L b.B) (clip L b.S) y a -
    I1WRun.lam (birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B)
      (clip L b.B) (clip L b.S) y a'

/-- `2 g_B` of `b` in the row's run at `x` (the left side of `LamGap2`). -/
def gB2 (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow) (b : PX.FH.BirthRec) (x : crd (QuC e) → ℝ) : ℝ :=
  2 * I1WRun.gB (W (rowII T F γ L e c h) x) (ofSample (QuC e) x) 0 L
    (zG (rowII T F γ L e c h) x b.k).st.k b.S

/-- **The core leading part**: the slice gap at the row's labels when they separate `B`; else at a fixed pair of
distinct inside labels; else (no site of `B` in `Λ`) `2 g_B`. The branch does not read `x`. -/
def lam (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow) (b : PX.FH.BirthRec) (x : crd (QuC e) → ℝ) : ℝ :=
  if inA F L h b ≠ inA' F L h b then
    sgap T F γ L e c h b x (ctxA F L h b) (inA F L h b) (inA' F L h b)
  else if hp : ∃ a a' : BHFibers.Inside (clip L b.B), a ≠ a' then
    sgap T F γ L e c h b x (ctxA F L h b) hp.choose hp.choose_spec.choose
  else gB2 T F γ L e c h b x

/-- **The leading-part provider of M11.** -/
def prov : LeadProv where
  afree L _ _ h s := afree F L h s
  lam L e c h b x := lam T F γ L e c h b x

end Prov

/-! ## 2. FREE-COEF -/

section Free
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

theorem spinSign_one_sub_sub (p : Fin 2) : |spinSign (1 - p) - spinSign p| = 2 := by
  fin_cases p <;> norm_num [spinSign]

theorem spinSign_sub_one_sub (p : Fin 2) : |spinSign p - spinSign (1 - p)| = 2 := by
  fin_cases p <;> norm_num [spinSign]

/-- **`|afree| = 2` at every active site** (`FreeCoefR`, at every record). -/
theorem freeCoefR (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : FreeCoefR (prov T F γ) L e n c := by
  intro h _ s hs
  show |afree F L h s| = 2
  unfold afree
  split_ifs with hL
  · unfold act at hs
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hs
    obtain ⟨hzz, hlo, hhi⟩ := hs
    have hi : (((⟨s.toNat, by omega⟩ : Fin L) : ℕ) : ℤ) = s := by
      simp only
      omega
    unfold lab
    rw [hi]
    rcases hzz with ⟨hz, hz'⟩ | ⟨hz', hz⟩
    · simp only [hlo, hhi, hz, hz', and_self, and_false, ite_true, ite_false]
      exact spinSign_one_sub_sub _
    · simp only [hlo, hhi, hz, hz', and_self, and_false, ite_true, ite_false]
      exact spinSign_sub_one_sub _
  · simp

/-- **Sanity (cheap construction)**: the constant `afree ≡ 2` satisfies `FreeCoefR` too. So the conjunct has no
content on its own; the sign of `afree` matters only to `FrozenRowsJD` (the free kind's remainder). -/
theorem prov_cheap_free (lamC : ℕ → (e : CD.Key) → T2Class → KRow → PX.FH.BirthRec → (crd (QuC e) → ℝ) → ℝ)
    (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    FreeCoefR ⟨fun _ _ _ _ _ => 2, lamC⟩ L e n c := by
  intro _ _ _ _
  norm_num

end Free

/-! ## 3. The gap-factor-2 link -/

section Gap
variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- **`LamGap2` at `prov`** (every kept row, every pivot birth, every point of `D_c^{gap}`). -/
theorem lamGap2 (hϑ : T.ϑ = T.fp.ϑ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    LamGap2 T F γ (prov T F γ) L e c := by
  intro h _ b hb x hx
  obtain ⟨-, hg⟩ := QPGateL.gapC2_of_domGap hϑ h x hx b hb
  show _ ≤ |lam T F γ L e c h b x|
  unfold lam
  split_ifs with h1 h2
  · exact hg _ _ _ h1
  · exact hg _ _ _ h2.choose_spec.choose_spec
  · unfold gB2
    exact le_abs_self _

end Gap

/-! ## 4. Homogeneity from the frozen leaf -/

section Hom
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **SLICE-HOM** (FROZEN, not proved; work order `QRM11_workorder.md` W1): at every safe core own block `(v, b)`
of an admissible plan, `B` has a site in `Λ`, and every slice gap of the birth matrix of `b` in row `v`'s run is
homogeneous of degree one under the joint dilations of `v`'s group, between points of `D_c^{gap}`. -/
def SliceHomR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → (clip L b.B).Nonempty ∧
      ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) →
        dilB (P.d.pivot (P.d.group v)) u x ∈ QPGateL.domRGap T F γ L e c →
          ∀ y a a', sgap T F γ L e c (c.rows.get v) b (dilB (P.d.pivot (P.d.group v)) u x) y a a' =
            u v * sgap T F γ L e c (c.rows.get v) b x y a a'

variable {T F γ}

theorem exists_ne_inside {L : ℕ} {Q : Finset (Fin L)} (hQ : Q.Nonempty) :
    ∃ a a' : BHFibers.Inside Q, a ≠ a' := by
  obtain ⟨i, hi⟩ := hQ
  refine ⟨fun _ => 0, fun _ => 1, fun h => ?_⟩
  have := congrFun h ⟨i, hi⟩
  simp at this

/-- **`HomRG` at `prov` from SLICE-HOM.** -/
theorem homRG_of_sliceHom {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hS : SliceHomR T F γ G C dstar L e n c) :
    QPGateC.HomRG T F γ G C dstar (prov T F γ) L e n c := by
  intro P hA v b hb x hx u hu hux
  obtain ⟨hne, hS'⟩ := hS P hA v b hb
  show lam T F γ L e c _ b _ = u v * lam T F γ L e c _ b x
  unfold lam
  split_ifs with h1 h2
  · exact hS' x hx u hu hux _ _ _
  · exact hS' x hx u hu hux _ _ _
  · exact absurd (exists_ne_inside hne) h2

/-! ### A sufficient split of SLICE-HOM (optional targets; stronger than `SliceHomR`) -/

variable (T F γ)

/-- The dilation of the own block of `v` alone (the other blocks of the group fixed). -/
def dilOwn {κ ι : Type*} [DecidableEq ι] (bk : κ → Option ι) (v : ι) (t : ℝ) (x : κ → ℝ) : κ → ℝ :=
  dilB bk (Function.update (fun _ => (1 : ℝ)) v t) x

/-- **W1a, block locality** (FROZEN, sufficient form): at a safe core own block, the slice gaps of `b` in row
`v`'s run do not read the coordinates of the OTHER pivot blocks of `v`'s group (any two samples that agree on
the own block and on the spectators have the same slice gaps). No domain. -/
def SliceLocR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → ∀ x x' : crd (QuC e) → ℝ,
      (∀ k, P.d.pivot (P.d.group v) k = some v ∨ P.d.pivot (P.d.group v) k = none → x k = x' k) →
        ∀ y a a', sgap T F γ L e c (c.rows.get v) b x y a a' = sgap T F γ L e c (c.rows.get v) b x' y a a'

/-- **W1b, own-block equivariance** (FROZEN, sufficient form; W9 `SpecHomN` for the Type II birth slice): at a
safe core own block, `B` has a site in `Λ`, and the slice gaps of `b` in row `v`'s run are homogeneous of degree
one under the dilation of the own block alone, from every point of `D_c^{gap}` (the dilated point need not lie in
`D_c^{gap}`). -/
def SliceEqvR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → (clip L b.B).Nonempty ∧
      ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ t : ℝ, 0 < t →
        ∀ y a a', sgap T F γ L e c (c.rows.get v) b (dilOwn (P.d.pivot (P.d.group v)) v t x) y a a' =
          t * sgap T F γ L e c (c.rows.get v) b x y a a'

variable {T F γ}

/-- **SLICE-HOM from W1a and W1b.** -/
theorem sliceHomR_of_split {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hA : SliceLocR T F γ G C dstar L e n c) (hB : SliceEqvR T F γ G C dstar L e n c) :
    SliceHomR T F γ G C dstar L e n c := by
  intro P hP v b hb
  obtain ⟨hne, hB'⟩ := hB P hP v b hb
  refine ⟨hne, fun x hx u hu _ y a a' => ?_⟩
  rw [hA P hP v b hb (dilB (P.d.pivot (P.d.group v)) u x) (dilOwn (P.d.pivot (P.d.group v)) v (u v) x)
    (fun k hk => ?_) y a a']
  · exact hB' x hx (u v) (hu v) y a a'
  · unfold dilOwn dilB
    rcases hk with hk | hk <;> simp [hk]

end Hom

/-! ## 5. The labels at a safe own block (what `FrozenRowsJD` reads of `lam`)

At a safe core own block whose active site lies in `Λ`, `lam` is the first branch: the slice gap at the row's
own labels, and the context is COMMON to the two labels (`ctxA_eq_of_safe`: the roadmap's risk "the two labels
need not differ in one slice label only" is excluded by `safeK` (iii) at `S0 ⊇ act`). -/

section Labels
variable {F : RuleFam} {γ : ℝ}

theorem one_sub_ne (p : Fin 2) : 1 - p ≠ p := by fin_cases p <;> decide

/-- At an active site in `Λ` the two labels differ. -/
theorem lab_ne_of_act {L : ℕ} (plus : Config L) {h : KRow} {s : ℤ} (hs : s ∈ act h) (h0 : 0 ≤ s)
    (hL : s < (L : ℤ)) :
    lab h.z h.I plus ⟨s.toNat, by omega⟩ ≠ lab h.z' h.I plus ⟨s.toNat, by omega⟩ := by
  unfold act at hs
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hs
  obtain ⟨hzz, hlo, hhi⟩ := hs
  have hi : (((⟨s.toNat, by omega⟩ : Fin L) : ℕ) : ℤ) = s := by
    simp only
    omega
  unfold lab
  rw [hi]
  rcases hzz with ⟨hz, hz'⟩ | ⟨hz', hz⟩
  · simp only [hlo, hhi, hz, hz', and_self, and_false, ite_true, ite_false]
    exact one_sub_ne _
  · simp only [hlo, hhi, hz, hz', and_self, and_false, ite_true, ite_false]
    exact (one_sub_ne _).symm

/-- **The row separates `B`**: an active site in `B ∩ Λ` makes the two inside labels differ. -/
theorem inA_ne_of_act {L : ℕ} {h : KRow} {b : PX.FH.BirthRec} {s : ℤ} (hs : s ∈ act h) (hB : InQ b s)
    (h0 : 0 ≤ s) (hL : s < (L : ℤ)) : inA F L h b ≠ inA' F L h b := by
  intro heq
  have hi : (⟨s.toNat, by omega⟩ : Fin L) ∈ clip L b.B := by
    rw [mem_clip]
    obtain ⟨h1, h2⟩ := hB
    simp only
    omega
  have := congrFun heq ⟨_, hi⟩
  exact lab_ne_of_act (F.plus L) hs h0 hL this

/-- **At a safe pivot the two labels agree on `S ∖ B`** (a site where they differ is active, hence affected;
an affected site off `qS b` is at distance `≥ d* a + 1 > 0` from the unclipped box, which contains `S`). -/
theorem lab_eq_of_safe {c : T2Class} {h : KRow} {b : PX.FH.BirthRec} {dstar : ℝ}
    (hs : safeK F γ dstar c h b) {L : ℕ} (plus : Config L) {i : Fin L} (hiS : i ∈ clip L b.S)
    (hiB : i ∉ clip L b.B) : lab h.z h.I plus i = lab h.z' h.I plus i := by
  by_contra hne
  have hact : ((i : ℕ) : ℤ) ∈ act h := by
    unfold lab at hne
    unfold act
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    split_ifs at hne with h1 h2 h2
    · exact absurd rfl hne
    · exact ⟨Or.inl ⟨h1.2.2, fun hz' => h2 ⟨h1.1, h1.2.1, hz'⟩⟩, h1.1, h1.2.1⟩
    · exact ⟨Or.inr ⟨h2.2.2, fun hz => h1 ⟨h2.1, h2.2.1, hz⟩⟩, h2.1, h2.2.1⟩
    · exact absurd rfl hne
  have hS0 := act_sub_S0 c h hact
  have hq : ((i : ℕ) : ℤ) ∉ qS b := by
    intro hq
    apply hiB
    rw [mem_clip]
    simpa [qS] using hq
  have hU : ((i : ℕ) : ℤ) ∈ boxU F γ b := by
    rw [mem_clip] at hiS
    unfold boxU
    simp only [Finset.mem_Icc]
    omega
  have h3 := hs.2.2 _ hU _ (Finset.mem_sdiff.2 ⟨hS0, hq⟩)
  simp only [sub_self, Int.cast_zero, abs_zero] at h3
  linarith [hs.2.1]

/-- **The context is common at a safe pivot.** -/
theorem ctxA_eq_of_safe {c : T2Class} {h : KRow} {b : PX.FH.BirthRec} {dstar : ℝ}
    (hs : safeK F γ dstar c h b) (L : ℕ) :
    I1FEmb.rs (clip L b.S \ clip L b.B) (lab h.z' h.I (F.plus L)) = ctxA F L h b := by
  funext j
  obtain ⟨hS, hB⟩ := Finset.mem_sdiff.1 j.2
  exact (lab_eq_of_safe hs _ hS hB).symm

/-- **`lam` at a safe own block** (the leading part `FrozenRowsJD` sees): with an active site in `B ∩ Λ`, `lam`
is the slice gap `λ^y_{z|B} − λ^y_{z'|B}` at the common context `y = z|_{S∖B} = z'|_{S∖B}`. -/
theorem lam_own (T : T2Par) {L : ℕ} {e : CD.Key} {c : T2Class} {h : KRow} {b : PX.FH.BirthRec}
    {dstar : ℝ} (hsafe : safeK F γ dstar c h b) {s : ℤ} (hs : s ∈ act h) (hB : InQ b s) (h0 : 0 ≤ s)
    (hL : s < (L : ℤ)) (x : crd (QuC e) → ℝ) :
    lam T F γ L e c h b x = sgap T F γ L e c h b x (ctxA F L h b) (inA F L h b) (inA' F L h b) ∧
      I1FEmb.rs (clip L b.S \ clip L b.B) (lab h.z' h.I (F.plus L)) = ctxA F L h b := by
  refine ⟨?_, ctxA_eq_of_safe hsafe L⟩
  have hne := inA_ne_of_act (F := F) hs hB h0 hL
  unfold lam
  simp only [ne_eq, hne, not_false_eq_true, ite_true]

end Labels

/-! ## 6. The composed result -/

section Top
variable {F : RuleFam} {γ : ℝ} {cut : CutFam F γ}

theorem allRec_mono {Q Q' : (L : ℕ) → CD.Key → ℕ → T2Class → Prop}
    (h : ∀ L e n c, Q L e n c → Q' L e n c) (hQ : AllRec F γ cut Q) : AllRec F γ cut Q' :=
  fun L ω j i t hf pv τ hτ hl keep => h _ _ _ _ (hQ L ω j i t hf pv τ hτ hl keep)

theorem allRec_of {Q : (L : ℕ) → CD.Key → ℕ → T2Class → Prop} (h : ∀ L e n c, Q L e n c) :
    AllRec F γ cut Q :=
  fun _ _ _ _ _ _ _ _ _ _ _ => h _ _ _ _

end Top

section TopF3
open QXFinal3 QPSpine QPBXTCLink

/-- **`GeoOpenR` (at `F3 P qStar`) from SLICE-HOM and `FrozenRowsJD` at `prov`**, every geometry and ledger. -/
theorem geoOpenR_of (P : DisorderLaw) (G : DRGeoP) {γ : ℝ} (hγ : (F3 P QUConst.qStar).InRange γ) (Ld : Ledg)
    (hS : AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (SliceHomR (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G (QUFin.Cs hγ) 2))
    (hJ : AllRec (F3 P QUConst.qStar) γ (cutYO (F3 P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJD (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ G
        (prov (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ) (QUFin.Cs hγ) 2 Ld)) :
    GeoOpenR P G hγ Ld :=
  ⟨prov (T3 P QUConst.qStar) (F3 P QUConst.qStar) γ,
    allRec_of fun L e n c => freeCoefR _ _ _ L e n c,
    allRec_mono (fun _ _ _ _ h => homRG_of_sliceHom h) hS,
    allRec_of fun L e _ c => lamGap2 rfl L e c, hJ⟩

/-- **`GeoOpenRg` (at `F3g Crec P qStar`) from SLICE-HOM and `FrozenRowsJD` at `prov`**, every geometry and
ledger (the `geo` field of `QREBRotC.TopInputsQC` at `Crec = new`, `G = geoI … (ι γ)`, `Ld = ledSpg`). -/
theorem geoOpenRg_of (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg)
    (hS : AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (SliceHomR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2))
    (hJ : AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (FrozenRowsJD (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G
        (prov (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ) (QUFin.Csg Crec hγ) 2 Ld)) :
    GeoOpenRg Crec P G hγ Ld :=
  ⟨prov (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ,
    allRec_of fun L e n c => freeCoefR _ _ _ L e n c,
    allRec_mono (fun _ _ _ _ h => homRG_of_sliceHom h) hS,
    allRec_of fun L e _ c => lamGap2 rfl L e c, hJ⟩

end TopF3

end QRM11
