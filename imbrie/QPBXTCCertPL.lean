import imbrie.QPBXTCCertP
import imbrie.QUGCaRoot
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCSel
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertB
import imbrie.QPDRCert
import imbrie.QPDRALine
import imbrie.QUBxRowsDR

/-! # QPBXTCCertPL · the ladder below the repaired DR-LINES and Y-TRI

Round of 2026-12-08 night (log `QP_CERTP_log.md` §5). The repaired statements are
`QPBXTCCertP.LinesPairStmtP` and `QPBXTCCertP.YTriStmtP`. This file splits each into named frozen
sub-statements and proves the assemblies; nothing here is a residual of its own.

**DR-LINES** (`linesPairP_of_ladder`). Per record of a surviving term (`AllRec`):
* the product box is `AII` (unit on `Qu e`, hard on the mask, unbounded on the exterior block of a
  left-clipped key): **proved** (`dom_sub_AII`, `AII_ray`);
* leading parts from a provider `Λp` (`afree` the free coefficient, `lam` the core eigenvalue
  difference): `FreeCoefR` (`|a| = 2` at active sites; elementary on paper) and `CoreLeadR` (M4 on
  `dom` for safe core pivots: homogeneity under the group's dilations, normalised gap `cg ε^{κ_B m}`);
* the frame route `Rt` (route B for the Type II row, kept abstract: remainder `Ψ`, comparison frames `π`,
  tested births `Ix`, weights `J`, moduli `M`, products `N`), with `GaugeR` (P3b and inertness),
  `SensR` (P5), `EndR` (P6), `ProdR` (P7) and `FrozenR` (P4 per kind with the closure
  `β_fro + Σ_b N_b ≤ rate(kind)`), assembled by `QUGCaRoot.pairLip_of_productFrames`.

**Y-TRI** (`yTriStmtP_of_ladder`), at the paper's pivot rule `pv = true`: `YSelR Good` (selection with Y
certificate and a structural predicate `Good` of the record), `YPlanR Good` (a `GeoOKP` triangular plan
for every record with `Good`), `YInertR` (the non-`BoxOK` births are `G.inert` for every kept row). -/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPT2Code QPBXT
  QPBXTC QPBXTCStop

namespace QPBXTCCertP

open CLEx QPBXTCSel QPBXTCCert QPBXTCCertB

/-! ## 1. The product box of a record (proved) -/

section Box
open QPDR QPDRA QPT2Moment

/-- **The product box of a Type II record**: on a site of `Qu e`, `[-1, 1]` (and `τ₀ ≤ |s|` on the
transverse channel of a mask site); on the exterior block of a left-clipped key (`QuC e ∖ Qu e`), no
bound (`D_c` bounds nothing there; the plan's Q-A1). -/
def AII (τ0 : ℝ) (e : CD.Key) (c : T2Class) (k : crd (QuC e)) : Set ℝ :=
  if k.1.1 ∈ Qu e then
    (if k.1.2 = 1 ∧ k.1.1 ∈ c.mask then {s | τ0 ≤ |s| ∧ |s| ≤ 1} else {s | |s| ≤ 1})
  else Set.univ

theorem AII_ray (τ0 : ℝ) (e : CD.Key) (c : T2Class) (k : crd (QuC e)) : RayConv (AII τ0 e c k) := by
  have hI : {s : ℝ | |s| ≤ 1} = Set.Icc (-1) 1 := by ext s; simp [abs_le]
  unfold AII
  split_ifs
  · exact rayConv_hard τ0
  · rw [hI]; exact rayConv_of_ordConnected Set.ordConnected_Icc
  · exact rayConv_of_ordConnected Set.ordConnected_univ

theorem rd_ofSample (S : Finset ℤ) (x : crd S → ℝ) (k : crd S) : rd (ofSample S x) k.1 = x k := by
  obtain ⟨⟨z, a⟩, hk⟩ := k
  have hz : z ∈ S := (Finset.mem_product.mp hk).1
  fin_cases a <;> simp [rd, ofSample, field, transverse, bond, hz]

theorem abs_rd_le {ω : Disorder} {z : ℤ} (h : QPCyl.BlockUnit ω z) (a : Fin 3) : |rd ω (z, a)| ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  fin_cases a <;> simpa [rd] using by assumption

/-- The domain of a record (it does not read the certificate data). -/
def domR (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    Set (crd (QuC e) → ℝ) :=
  {x | ofSample (QuC e) x ∈ Dom T F γ L (Qu e) c}

/-- **`D_c ⊆ Π AII`** (proved). -/
theorem dom_sub_AII (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) :
    domR T F γ L e c ⊆ QPDR.Prod (AII (F.n γ).τ0 e c) := by
  intro x hx k
  obtain ⟨hunit, hmask, -⟩ := hx
  have hv := rd_ofSample (QuC e) x k
  unfold AII
  split_ifs with hq hm
  · have hb := abs_rd_le (hunit _ hq) k.1.2
    have hm2 := hmask _ hm.2 hq
    have ht : transverse (ofSample (QuC e) x) k.1.1 = x k := by
      rw [← hv]
      show transverse _ k.1.1 = rd _ (k.1.1, k.1.2)
      simp [rd, hm.1]
    refine ⟨by rw [← ht]; exact hm2, ?_⟩
    rw [← hv]; exact hb
  · have hb := abs_rd_le (hunit _ hq) k.1.2
    show |x k| ≤ 1
    rw [← hv]; exact hb
  · exact Set.mem_univ _

end Box

/-! ## 2. Records, own-block witnesses, leading parts -/

section Rec
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ)

/-- A property of every record of a surviving term at a capped shell (any pivot rule, any selection). -/
def AllRec (Q : (L : ℕ) → CD.Key → ℕ → T2Class → Prop) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ (pv : PX.FH.BirthRec → Bool), ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ keep : SInfo L → Bool,
          Q L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i pv keep τ)

end Rec

/-- **An own-block witness**: a free site, or a pivot birth. -/
inductive OwnW
  | free (s : ℤ)
  | core (b : PX.FH.BirthRec)

/-- **The provider of the leading parts** (on paper: `afree … h s = spinSign z_s − spinSign z'_s` of the
two labels of `h` at `s`, DR (8.3); `lam … h b` = the difference of the two eigenvalues of the slice of
the birth matrix of `b` at the common context and the two labels of `h` on `b.B`, at the state after
the completed pass of clock `b.k` of the class's run: the Type II copy of `QCRem.lamR`, the plan's
`lamII`). -/
structure LeadProv where
  afree : ℕ → (e : CD.Key) → T2Class → KRow → ℤ → ℝ
  lam : ℕ → (e : CD.Key) → T2Class → KRow → PX.FH.BirthRec → (crd (QuC e) → ℝ) → ℝ

/-- The leading part of a witness. -/
def OwnW.lead (Λp : LeadProv) (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow) :
    OwnW → (crd (QuC e) → ℝ) → ℝ
  | .free s => fun x => Λp.afree L e c h s * (if hs : (s, (0 : Fin 3)) ∈ crd (QuC e) then x ⟨(s, 0), hs⟩ else 0)
  | .core b => Λp.lam L e c h b

/-- The plan-free validity of a witness for a row (`FreeOwn` / `CoreOwnAtP` without the plan's data). -/
def OwnOK (G : DRGeoP) (c : T2Class) (h : KRow) : OwnW → Prop
  | .free s => s ∈ act h ∧ ∀ b ∈ c.hist, b.k < h.t → ¬ InQ b s
  | .core b => b ∈ c.piv ∧ b.k < h.t ∧ (∃ x ∈ act h, InQ b x) ∧ G.safe c h b

section Own
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- The witness is the own block of row `v` in the plan. -/
def OwnAt (G : DRGeoP) {C : I1BRun.Consts} {dstar : ℝ} (P : Plan T F γ L e n c C dstar)
    (v : Fin c.rows.length) : OwnW → Prop
  | .free s => FreeOwnAt P v s
  | .core b => CoreOwnAtP G P v b

theorem ownOK_of_ownAt {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} : ∀ {o : OwnW}, OwnAt G P v o → OwnOK G c (c.rows.get v) o
  | .free _, ⟨_, _, h2, h3, _⟩ => ⟨h2, h3⟩
  | .core _, ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩

theorem exists_ownAt {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} (h : FreeOwn P v ∨ CoreOwnP G P v) : ∃ o, OwnAt G P v o := by
  rcases h with ⟨s, hs⟩ | ⟨b, hb⟩
  · exact ⟨.free s, hs⟩
  · exact ⟨.core b, hb⟩

end Own

/-! ## 3. The frozen sub-statements of DR-LINES (per record) -/

/-- **The frame route of the Type II rows of one record** (route B, kept abstract; on paper the
`FRow` copy of `QUO2a.Phi`/`QCRem.PsiRt` at the class's formal run `frun`, sample `ofSample (QuC e)`,
mask `maskFn (Qu e) c`, history `c.hist`): per row `h` and witness `o`, the tested births `Ix`, the
remainder `Ψ` at frozen frames, the comparison frames `π x y`, weights `J`, endpoint moduli `M`, products
`N`. -/
structure RouteII (Fm : Type) [PseudoMetricSpace Fm] (e : CD.Key) where
  Ix : KRow → OwnW → Finset PX.FH.BirthRec
  Ψ : KRow → OwnW → (crd (QuC e) → ℝ) → (PX.FH.BirthRec → Fm) → ℝ
  π : KRow → (crd (QuC e) → ℝ) → (crd (QuC e) → ℝ) → PX.FH.BirthRec → Fm
  J : KRow → OwnW → PX.FH.BirthRec → (crd (QuC e) → ℝ) → ℝ
  M : KRow → PX.FH.BirthRec → (crd (QuC e) → ℝ) → crd (QuC e) → ℝ
  N : KRow → OwnW → PX.FH.BirthRec → crd (QuC e) → ℝ

section Ladder
variable (T2 : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
  (Λp : LeadProv) {Fm : Type} [PseudoMetricSpace Fm]

/-- The remainder of row `h` with witness `o` (row value minus the leading part). -/
def remR (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow) (o : OwnW) (x : crd (QuC e) → ℝ) : ℝ :=
  rowVal T2 F γ L (Qu e) c h (ofSample (QuC e) x) - OwnW.lead Λp L e c h o x

/-- **FREE-COEF** (DR (8.3), elementary): the free coefficient has modulus `2` at every active site of
every kept row. -/
def FreeCoefR (L : ℕ) (e : CD.Key) (_n : ℕ) (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ s ∈ act h, |Λp.afree L e c h s| = 2

/-- **CORE-LEAD** (M4 on `dom`; the plan's A5-core = P8 of `DR_workorder_late.md`, with W9 `SpecHomN` for
the homogeneity and the gate-to-gap lemma A8 for the normalised gap; Type I: `QUDRBirth.CoreM4`): for
every admissible plan and safe core own block at `b`, `lam` is homogeneous of degree one under the
group's joint dilations and has gap `cg ε^{κ_B m}` per unit of the block's sup norm, on `dom`. -/
def CoreLeadR (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T2 F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b →
      (∀ x ∈ domR T2 F γ L e c, ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) →
        ImbrieModel.SLRows.dilB (P.d.pivot (P.d.group v)) u x ∈ domR T2 F γ L e c →
          Λp.lam L e c (c.rows.get v) b (ImbrieModel.SLRows.dilB (P.d.pivot (P.d.group v)) u x) =
            u v * Λp.lam L e c (c.rows.get v) b x) ∧
      ∀ x ∈ domR T2 F γ L e c, ∀ N, ImbrieModel.SLRows.IsNorm (P.d.pivot (P.d.group v)) x v N →
        G.cg * (F.P γ).ε ^ ((kOf T2 F γ).κB * P.d.tag v) * N ≤ |Λp.lam L e c (c.rows.get v) b x|

/-- **GAUGE** (P3b + inertness; Type I: `QUO2a.GaugeStmt` with `QUP4.RingInertEndStmt` /
`QUGCaRoot.RingInertΦStmt`, and `QCRem.FrozenCorePsiStmt`'s gauge clause for `Λ`): the remainder at
`y` is `Ψ` at the comparison frames of base `x`, and at `x` at the base frames. -/
def GaugeR (Rt : (L : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII Fm e) (L : ℕ) (e : CD.Key) (n : ℕ)
    (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ o, OwnOK G c h o →
    (∀ x ∈ domR T2 F γ L e c,
      remR T2 F γ Λp L e c h o x = (Rt L e n c).Ψ h o x ((Rt L e n c).π h x x)) ∧
    ∀ S : Finset (crd (QuC e)), ∀ x ∈ domR T2 F γ L e c, ∀ y ∈ domR T2 F γ L e c,
      QPDRA2.Rel (AII (F.n γ).τ0 e c) S x y →
        remR T2 F γ Λp L e c h o y = (Rt L e n c).Ψ h o y ((Rt L e n c).π h x y)

/-- **SENS** (P5, based form; Type I: `QUO2a.SensStmt`, `QCRem.SensPsiStmt`, proved from `LedgerLip` by
`QUP5.sens_of_ledgerLip`). -/
def SensR (Rt : (L : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII Fm e) (L : ℕ) (e : CD.Key) (n : ℕ)
    (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ o, OwnOK G c h o →
    (∀ b ∈ (Rt L e n c).Ix h o, ∀ y ∈ domR T2 F γ L e c, 0 ≤ (Rt L e n c).J h o b y) ∧
    ∀ S : Finset (crd (QuC e)), ∀ x ∈ domR T2 F γ L e c, ∀ y ∈ domR T2 F γ L e c,
      QPDRA2.Rel (AII (F.n γ).τ0 e c) S x y →
        |(Rt L e n c).Ψ h o y ((Rt L e n c).π h x y) - (Rt L e n c).Ψ h o y ((Rt L e n c).π h x x)| ≤
          ∑ b ∈ (Rt L e n c).Ix h o, (Rt L e n c).J h o b y *
            dist ((Rt L e n c).π h x y b) ((Rt L e n c).π h x x b)

/-- **END** (P6; Type I: `QUO2a.EndStmt`, `QUO2b.endStmt_P6`), asked only where the weight is nonzero. -/
def EndR (Rt : (L : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII Fm e) (L : ℕ) (e : CD.Key) (n : ℕ)
    (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ o, OwnOK G c h o →
    ∀ S : Finset (crd (QuC e)), ∀ x ∈ domR T2 F γ L e c, ∀ y ∈ domR T2 F γ L e c,
      QPDRA2.Rel (AII (F.n γ).τ0 e c) S x y → ∀ b ∈ (Rt L e n c).Ix h o, (Rt L e n c).J h o b y ≠ 0 →
        dist ((Rt L e n c).π h x y b) ((Rt L e n c).π h x x b) ≤
          QPDRA2.rho S ((Rt L e n c).M h b y) x y

/-- **PROD** (P7, product form; Type I: `QUO2a.ProdStmt`, `QUP5.prod_of_bounds`). -/
def ProdR (Rt : (L : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII Fm e) (L : ℕ) (e : CD.Key) (n : ℕ)
    (c : T2Class) : Prop :=
  ∀ h ∈ c.rows, ∀ o, OwnOK G c h o → ∀ b ∈ (Rt L e n c).Ix h o, ∀ y ∈ domR T2 F γ L e c, ∀ k,
    (Rt L e n c).J h o b y * (Rt L e n c).M h b y k ≤ (Rt L e n c).N h o b k

/-- **FROZEN** (P4 per kind with the closure; Type I: `QUO2a.FrozenFreeStmt` + `FreeClosure` (free),
`QCRem.FrozenCorePsiStmt` (core, frozen rate `2b̃^{τm}` + closure `b̃^{τm}` = `PK.rate (core m)`); the
`up` (DR (8.6)) and `low` (DR (8.4)) kinds are new): for every admissible plan and own-block witness of
row `v`, a frozen-frame pair bound of `Ψ` at base frames over the pivot coordinates of `v`'s group, at
rates `β_fro` with `β_fro k + Σ_b N_b(k) ≤ rate(kind v k)`. -/
def FrozenR (Rt : (L : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII Fm e) (L : ℕ) (e : CD.Key) (n : ℕ)
    (c : T2Class) : Prop :=
  ∀ P : Plan T2 F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    ∃ βf : crd (QuC e) → ℝ,
      (∀ x ∈ domR T2 F γ L e c, ∀ y ∈ domR T2 F γ L e c,
        QPDRA2.Rel (AII (F.n γ).τ0 e c) (QPDR.piv (P.d.pivot (P.d.group v))) x y →
          |(Rt L e n c).Ψ (c.rows.get v) o y ((Rt L e n c).π (c.rows.get v) x x) -
            (Rt L e n c).Ψ (c.rows.get v) o x ((Rt L e n c).π (c.rows.get v) x x)| ≤
            QPDRA2.rho (QPDR.piv (P.d.pivot (P.d.group v))) βf x y) ∧
      ∀ k ∈ QPDR.piv (P.d.pivot (P.d.group v)),
        βf k + ∑ b ∈ (Rt L e n c).Ix (c.rows.get v) o, (Rt L e n c).N (c.rows.get v) o b k ≤
          (P.kind v k).rate C dstar

end Ladder

/-! ## 4. The assembly of DR-LINES -/

section Assembly
open QPDR QPDRA ImbrieModel.SLRows QPT2Moment QUBxRowsDR

theorem pairLip_mono {κ : Type*} {A : κ → Set ℝ} {S : Finset κ} {β β' : κ → ℝ} {D : Set (κ → ℝ)}
    {g : (κ → ℝ) → ℝ} (hβ : ∀ k ∈ S, β k ≤ β' k) (h : QPDRA2.PairLip A S β D g) :
    QPDRA2.PairLip A S β' D g := by
  intro x hx y hy hr
  refine (h x hx y hy hr).trans (Finset.sum_le_sum fun k hk => ?_)
  exact mul_le_mul_of_nonneg_right (hβ k hk) (abs_nonneg _)

variable {T2 : T2Par} {F : RuleFam} {γ : ℝ} {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}
  {Λp : LeadProv} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- The leading part of an admissible own block is a `Lead` of the plan's certificate class, with gap
at least the plan's `g'`. -/
theorem exists_lead (hF : FreeCoefR Λp L e n c) (hC : CoreLeadR T2 F γ G C dstar Λp L e n c)
    {P : Plan T2 F γ L e n c C dstar} (hA : AdmP G P) (v : Fin c.rows.length) {o : OwnW}
    (ho : OwnAt G P v o) :
    ∃ l : Lead (cc T2 F γ L e n c P.d) v, P.g' v ≤ l.g' ∧
      ∀ x, l.Λ x = OwnW.lead Λp L e c (c.rows.get v) o x := by
  cases o with
  | free s =>
    obtain ⟨a, ha, hs, -, hblk, -, -, hg'⟩ := ho
    obtain ⟨k₀, hk₀⟩ := P.pivot_ne v
    have hk₀s : k₀.1 = (s, 0) := (hblk k₀).mp hk₀
    have hb : ∀ k, (cc T2 F γ L e n c P.d).pivot ((cc T2 F γ L e n c P.d).group v) k = some v ↔
        k = k₀ := fun k => by
      refine (hblk k).trans ⟨fun h => Subtype.ext (h.trans hk₀s.symm), fun h => by rw [h]; exact hk₀s⟩
    have hmem : (s, (0 : Fin 3)) ∈ crd (QuC e) := hk₀s ▸ k₀.2
    refine ⟨Lead.free k₀ hb (Λp.afree L e c (c.rows.get v) s), ?_, fun x => ?_⟩
    · show P.g' v ≤ |Λp.afree L e c (c.rows.get v) s|
      rw [hF _ (List.get_mem _ _) s hs]; rw [ha] at hg'; exact hg'
    · show Λp.afree L e c (c.rows.get v) s * x k₀ = _
      simp only [OwnW.lead, hmem, ↓reduceDIte]
      congr 2
      exact Subtype.ext hk₀s
  | core b =>
    have hb := hC P hA v b ho
    refine ⟨⟨Λp.lam L e c (c.rows.get v) b, G.cg * (F.P γ).ε ^ ((kOf T2 F γ).κB * P.d.tag v),
      fun x hx u hu hux => hb.1 x hx u hu hux, fun x hx N hN => hb.2 x hx N hN⟩, ho.2.2.2.2.2.2.2,
      fun x => rfl⟩

/-- **DR-LINES for one record from its ladder.** -/
theorem linesPair_of_parts_rec {Fm : Type} [PseudoMetricSpace Fm]
    (Rt : (L : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII Fm e)
    (hF : FreeCoefR Λp L e n c) (hC : CoreLeadR T2 F γ G C dstar Λp L e n c)
    (hG : GaugeR T2 F γ G Λp Rt L e n c) (hS : SensR T2 F γ G Rt L e n c)
    (hE : EndR T2 F γ G Rt L e n c) (hP : ProdR T2 F γ G Rt L e n c)
    (hZ : FrozenR T2 F γ G C dstar Rt L e n c)
    (P : Plan T2 F γ L e n c C dstar) (hA : AdmP G P) : Nonempty (LinesPair P) := by
  have hex : ∀ v : Fin c.rows.length, ∃ o, OwnAt G P v o := fun v => exists_ownAt (hA.1 v).1
  choose o ho using hex
  have hl : ∀ v, ∃ l : Lead (cc T2 F γ L e n c P.d) v, P.g' v ≤ l.g' ∧
      ∀ x, l.Λ x = OwnW.lead Λp L e c (c.rows.get v) (o v) x :=
    fun v => exists_lead hF hC hA v (ho v)
  choose l hlg hlΛ using hl
  refine ⟨⟨AII (F.n γ).τ0 e c, dom_sub_AII T2 F γ L e c, AII_ray (F.n γ).τ0 e c, l, hlg, fun v => ?_⟩⟩
  set h := c.rows.get v
  have hok := ownOK_of_ownAt (ho v)
  have hmem : h ∈ c.rows := List.get_mem _ _
  obtain ⟨hgx, hgy⟩ := hG h hmem (o v) hok
  obtain ⟨hJ0, hsens⟩ := hS h hmem (o v) hok
  obtain ⟨βf, hfro, hclos⟩ := hZ P hA v (o v) (ho v)
  have hg : (fun x => (cc T2 F γ L e n c P.d).row v x - (l v).Λ x) =
      remR T2 F γ Λp L e c h (o v) := by
    funext x
    rw [hlΛ v x]
    rfl
  have key := QUGCaRoot.pairLip_of_productFrames (A := AII (F.n γ).τ0 e c)
    (S := QPDR.piv (P.d.pivot (P.d.group v))) (β := βf) (D := domR T2 F γ L e c)
    (g := remR T2 F γ Λp L e c h (o v)) ((Rt L e n c).Ix h (o v)) ((Rt L e n c).Ψ h (o v))
    ((Rt L e n c).π h) ((Rt L e n c).J h (o v)) ((Rt L e n c).M h) ((Rt L e n c).N h (o v))
    hJ0 (fun b hb y hy k _ => hP h hmem (o v) hok b hb y hy k)
    (fun x hx y hy hr => hgy _ x hx y hy hr) hgx hfro
    (fun x hx y hy hr => hsens _ x hx y hy hr)
    (fun x hx y hy hr b hb hJ => hE h hmem (o v) hok _ x hx y hy hr b hb hJ)
  rw [hg]
  exact pairLip_mono hclos key

variable (T2 F γ G C dstar Λp) in
/-- **The repaired DR-LINES from its ladder** (any family, cut, route, providers). -/
theorem linesPairP_of_ladder (cut : CutFam F γ) {Fm : Type} [PseudoMetricSpace Fm]
    (Rt : (L : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII Fm e)
    (hF : AllRec F γ cut (FreeCoefR Λp)) (hC : AllRec F γ cut (CoreLeadR T2 F γ G C dstar Λp))
    (hG : AllRec F γ cut (GaugeR T2 F γ G Λp Rt)) (hS : AllRec F γ cut (SensR T2 F γ G Rt))
    (hE : AllRec F γ cut (EndR T2 F γ G Rt)) (hP : AllRec F γ cut (ProdR T2 F γ G Rt))
    (hZ : AllRec F γ cut (FrozenR T2 F γ G C dstar Rt)) :
    LinesPairStmtP F γ cut T2 G C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  exact linesPair_of_parts_rec Rt (hF L ω j i t hf pv τ hτ hne keep) (hC L ω j i t hf pv τ hτ hne keep)
    (hG L ω j i t hf pv τ hτ hne keep) (hS L ω j i t hf pv τ hτ hne keep)
    (hE L ω j i t hf pv τ hτ hne keep) (hP L ω j i t hf pv τ hτ hne keep)
    (hZ L ω j i t hf pv τ hτ hne keep) P hA

end Assembly

/-! ## 5. The ladder of Y-TRI (paper's pivot rule) -/

section YLadder
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (k : QUY2Erase.YConsts)
  (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)

/-- **Y-SEL** (CP2-B §§4–7, 9; the plan's B3): at the paper's pivot rule, every surviving term of a capped
shell has a selection whose erased copies carry a Y certificate and whose record has the structural
property `Good` (on paper: slot data, the plan's `SlotData` of B1, from Hall B4, pivots B5, tags B6,
distances B7). -/
def YSelR (Good : (L : ℕ) → CD.Key → ℕ → T2Class → Prop) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ keep : SInfo L → Bool,
          Nonempty (QUY2Erase.YCert (copiesOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))
            (grade F γ ω L j i) k) ∧
          Good L (key F γ ω L j i) (grade F γ ω L j i) (recC F γ L ω j i (fun _ => true) keep τ)

/-- **Y-PLAN** (mechanical; the plan's B1 + B2 numerics): every record with `Good` has a triangular plan
that is geometrically admissible at `G` (`GeoOKP`). -/
def YPlanR (Good : (L : ℕ) → CD.Key → ℕ → T2Class → Prop) : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class), Good L e n c →
    ∃ P : TriPlan T2 F γ L e n c C dstar, GeoOKP G P.toPlan

/-- **Y-INERT** (the plan's A10/Q-A2; Type I: `QUGCeGuard.ringInertStmt_F3_final`): at the paper's pivot
rule the non-`BoxOK` births of the local history are `G.inert` for every kept row born after them. -/
def YInertR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, ∀ keep : SInfo L → Bool,
        ∀ h ∈ (recC F γ L ω j i (fun _ => true) keep τ).rows,
          ∀ b ∈ locHist F γ L ω j (key F γ ω L j i), b.k < h.t →
            ¬ QUBxRowsRef.BoxOK F γ L ω j (key F γ ω L j i) b →
              G.inert (recC F γ L ω j i (fun _ => true) keep τ) h b

/-- **The repaired Y-TRI from its ladder.** -/
theorem yTriStmtP_of_ladder (Good : (L : ℕ) → CD.Key → ℕ → T2Class → Prop)
    (hS : YSelR F γ cut k Good) (hP : YPlanR F γ T2 G C dstar Good) (hI : YInertR F γ cut G) :
    YTriStmtP F γ cut T2 k G C dstar := by
  intro L ω j i t
  refine ⟨fun _ => true, fun hf τ hτ hne => ?_⟩
  obtain ⟨keep, hY, hG⟩ := hS L ω j i t hf τ hτ hne
  obtain ⟨P, hP'⟩ := hP L _ _ _ hG
  exact ⟨keep, hY, P, hP', readCov_of_pivCov G (pivCov_true L ω j i)
    (hI L ω j i t hf τ hτ keep)⟩

end YLadder

end QPBXTCCertP
