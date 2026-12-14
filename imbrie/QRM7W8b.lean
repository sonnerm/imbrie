import imbrie.QPBXMEx
import imbrie.QPBXCarry
import imbrie.QPBXRec
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXWO
import imbrie.QPClsWin
import imbrie.QPRun
import imbrie.QRM7W8

/-! # QRM7W8b · M7 W8, half 2 of `ActInWinsR`: from the labeled J2 to `WinsCover` (term side and run reduction)

Round of 2026-12-09 (night+). Log: `QR_M7_W8_log.md`. New file.

**Term side.** `SuppL W e`: every labeling of `e` (plan `stdPlanC cut`, every cut) has its value supported on
`W` (`MFI.SupportedOn`, identity off `W`). `ShOK e`: every shell node of `e` (at every depth that `labelingsC`
descends) has a set `B` inside all of its windows on which its principal is `SuppL`.
**`inWins_of_shOK`**: under `ShOK e`, every labeling `τ` of `e` with `lEvalC τ ≠ 0` satisfies `InWinsL` (any
`plus`). Route: a nonzero value forces every node's block `QPBXW.cmp σ.S z0 z0' (lEvalC a0) ≠ 0`; a nonzero entry `(u, v)`
of it has `u = v` off `B` (support) and `u = z0`, `v = z0'` on `σ.S`, while `z0 = z0' = 0` off `σ.S` (`labs`).
So the pair's active sites lie in `B`, which lies in every window.

**Run side.** `LJ2 e`: the labeled J2 (record expressions `SuppL` on the booking sites, pending ones on the base
sites). `ShInv` (every expression of the ledger is `ShOK`) is carried along the run given `LJ2` at every clock
(`shInv_texCAt`); the root is `ShOK` (`shOK_root`). Frozen leaf **`LJ2RunStmt F γ`** (`LJ2` at every clock of the
run on the unit box); **`actInWinsR_of_LJ2 : LJ2RunStmt F γ → ActInWinsR F γ cut`** for every cut, and
`actWinR_of_LJ2`. `LJ2` itself is proved in `QRM7W8d`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPRun QPBXM QPBXW QPBXT QPBXTC QPBXTCStop

namespace QRM7

open CLEx QPClsWin

variable {L : ℕ}

/-! ## 1. Small facts on blocks and labels -/

/-- The block on no sites is the operator itself. -/
theorem w8_cmp_empty (z z' : Config L) (X : Op L) : QPBXW.cmp ∅ z z' X = X := by
  have h : ∀ w : Config L, proj (∅ : Finset (Fin L)) w = 1 := by
    intro w
    unfold proj
    have : (fun u : Config L => if Agree (∅ : Finset (Fin L)) w u then (1 : ℂ) else 0) = fun _ => 1 := by
      funext u
      simp [Agree]
    rw [this]
    rfl
  simp [QPBXW.cmp, h]

/-- A nonzero entry of a block. -/
theorem w8_cmp_entry {S : Finset (Fin L)} {z z' : Config L} {X : Op L} {u v : Config L}
    (h : QPBXW.cmp S z z' X u v ≠ 0) : Agree S z u ∧ Agree S z' v ∧ X u v ≠ 0 := by
  simp only [QPBXW.cmp, proj, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  by_cases hu : Agree S z u
  · by_cases hv : Agree S z' v
    · simp only [hu, hv, ↓reduceIte, one_mul, mul_one] at h
      exact ⟨hu, hv, h⟩
    · simp [hv] at h
  · simp [hu] at h

/-- A nonzero block has a nonzero entry. -/
theorem w8_cmp_ne {S : Finset (Fin L)} {z z' : Config L} {X : Op L} (h : QPBXW.cmp S z z' X ≠ 0) :
    ∃ u v, Agree S z u ∧ Agree S z' v ∧ X u v ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  ext u v
  by_contra he
  obtain ⟨hu, hv, hX⟩ := w8_cmp_entry he
  exact hX (hn u v hu hv)

theorem w8_cmp_zero (S : Finset (Fin L)) (z z' : Config L) : QPBXW.cmp S z z' (0 : Op L) = 0 := by
  simp [QPBXW.cmp]

/-- A label vanishes off its sites. -/
theorem w8_labs_off {S : Finset (Fin L)} {z : Config L} (hz : z ∈ labs S) {s : Fin L} (hs : s ∉ S) :
    z s = 0 := (Finset.mem_filter.1 hz).2 s hs

/-- An active site of a pair is a site where the two labels differ. -/
theorem w8_diffZ {p z z' : Config L} {x : ℤ} (h : DiffZ p z z' x) :
    ∃ s : Fin L, ((s : ℕ) : ℤ) = x ∧ z s ≠ z' s := by
  rcases h with ⟨⟨s, hs, rfl⟩, hn⟩ | ⟨⟨s, hs, rfl⟩, hn⟩
  · refine ⟨s, rfl, fun he => hn ⟨s, he ▸ hs, rfl⟩⟩
  · refine ⟨s, rfl, fun he => hn ⟨s, he.symm ▸ hs, rfl⟩⟩

/-! ## 2. Zero propagation through the node operations -/

theorem w8_foldl_comm_zero : ∀ (l : List (Op L)) (x : Op L), (x = 0 ∨ (0 : Op L) ∈ l) →
    l.foldl (fun Y A => PX.comm A Y) x = 0
  | [], x, h => by
      rcases h with h | h
      · simpa using h
      · simp at h
  | A :: l, x, h => by
      simp only [List.foldl_cons]
      apply w8_foldl_comm_zero l
      rcases h with h | h
      · left; subst h; simp [PX.comm]
      · rcases List.mem_cons.1 h with h | h
        · left; subst h; simp [PX.comm]
        · right; exact h

theorem w8_G_zero_seed {m : ℕ} (φ : Fin m → Op L) : QPBXMono.G (0 : Op L) φ = 0 :=
  w8_foldl_comm_zero _ _ (Or.inl rfl)

theorem w8_G_zero_shell {m : ℕ} (x : Op L) (φ : Fin m → Op L) (k : Fin m) (hk : φ k = 0) :
    QPBXMono.G x φ = 0 :=
  w8_foldl_comm_zero _ _ (Or.inr (hk ▸ List.mem_ofFn.2 ⟨k, rfl⟩))

theorem w8_shellHom_zero_ker (c : ℝ) (X : Op L) : QPBXMono.shellHom c 0 X = 0 := by
  simp only [QPBXMono.shellHom, AddMonoidHom.mk'_apply, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
  have : (Matrix.of fun _ _ : Config L => (0 : ℂ)) = 0 := rfl
  rw [this]
  simp [PX.antisym]

theorem w8_numF_zero (d : NumD L) : numF d (0 : Op L) = 0 := by
  funext u v
  exact numV_zero d u v

theorem w8_uop_zero_ne {k : UKind L} {X : Op L} (h : k.op X ≠ 0)
    (hk : ∀ σ c κ n cs, k ≠ .shell σ c κ n cs) : X ≠ 0 := by
  intro hX
  subst hX
  apply h
  cases k with
  | pinch => simp [UKind.op, PX.pinch]
  | offd => simp [UKind.op, PX.pinch]
  | conj T => simp [UKind.op]
  | note m => simp [UKind.op]
  | shell σ c κ n cs => exact absurd rfl (hk σ c κ n cs)

/-! ## 3. The term invariant -/

/-- **Labeled support**: every labeling of `e` under the canonical plan (every cut) has its value supported
on `W`. -/
def SuppL (W : Finset (Fin L)) (e : CEx L) : Prop :=
  ∀ (cut : Note L → Bool), ∀ a ∈ labelingsC (stdPlanC cut) e, MFI.SupportedOn W (lEvalC a)

theorem SuppL.mono {W W' : Finset (Fin L)} (h : W ⊆ W') {e : CEx L} (he : SuppL W e) : SuppL W' e :=
  fun cut a ha => (he cut a ha).mono h

/-- **Shell nodes with a supported principal**: every shell node of `e` met by `labelingsC` has a set `B` of
sites inside all of its windows on which its principal is `SuppL`. -/
def ShOK : CEx L → Prop
  | .tex _ => True
  | .leaf _ _ => True
  | .res .. => True
  | .pinch e => ShOK e
  | .offd e => ShOK e
  | .conj _ e => ShOK e
  | .note _ e => ShOK e
  | .word _ s _ sh => ShOK s ∧ ∀ k, ShOK (sh k)
  | .shell σ _ _ p _ _ cs =>
      (∃ B : Finset (Fin L), (∀ I ∈ σ.wins, ∀ s ∈ B, I.lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ I.hi) ∧
        SuppL B p) ∧ ShOK p ∧ ∀ k, ShOK (cs k)

/-- **`WinsCover` at one shell node** from a supported principal and a nonzero block. -/
theorem w8_winsCover_node {σ : SInfo L} (plusAt : ℕ → Config L) {z0 z0' : Config L}
    (hz0 : z0 ∈ labs σ.S) (hz0' : z0' ∈ labs σ.S) {X : Op L} {B : Finset (Fin L)}
    (hB : ∀ I ∈ σ.wins, ∀ s ∈ B, I.lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ I.hi)
    (hX : MFI.SupportedOn B X) (hne : QPBXW.cmp σ.S z0 z0' X ≠ 0) : WinsCover σ plusAt z0 z0' := by
  obtain ⟨u, v, hu, hv, huv⟩ := w8_cmp_ne hne
  refine winsCover_of_core {x | ∃ s ∈ B, ((s : ℕ) : ℤ) = x} ?_ ?_
  · rintro I hI x ⟨s, hs, rfl⟩
    exact hB I hI s hs
  · intro I hI x hx
    obtain ⟨hd, -⟩ := (mem_act_rowAt σ plusAt z0 z0' I x).1 hx
    obtain ⟨s, rfl, hs⟩ := w8_diffZ hd
    refine ⟨s, ?_, rfl⟩
    by_contra hsB
    by_cases hsS : s ∈ σ.S
    · apply huv
      apply QPBXCarry.entry_eq_zero hX s hsB u v
      rw [hu s hsS, hv s hsS]
      exact hs
    · exact hs ((w8_labs_off hz0 hsS).trans (w8_labs_off hz0' hsS).symm)

/-- Membership in the label pairs gives labels. -/
theorem w8_mem_pairs {S : Finset (Fin L)} {w : Config L × Config L} (h : w ∈ pairs S) :
    w.1 ∈ labs S ∧ w.2 ∈ labs S := by
  unfold pairs at h
  rw [Finset.mem_toList, Finset.mem_product] at h
  exact h

/-- **Half 2, term side**: under `ShOK`, a labeling with a nonzero value satisfies `InWinsL`. -/
theorem inWins_of_shOK (plusAt : ℕ → Config L) (cut : Note L → Bool) :
    ∀ e : CEx L, ShOK e → ∀ τ ∈ labelingsC (stdPlanC cut) e, lEvalC τ ≠ 0 → InWinsL plusAt (toL τ)
  | .tex _, _, τ, hτ, _ => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; exact trivial
  | .leaf _ _, _, τ, hτ, _ => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; exact trivial
  | .res .., _, τ, hτ, _ => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; exact trivial
  | .pinch e, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      refine ⟨trivial, inWins_of_shOK plusAt cut e he a ha ?_⟩
      intro h0
      apply hne
      simp [lEvalC, h0, w8_cmp_zero, UKind.op, PX.pinch]
  | .offd e, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      refine ⟨trivial, inWins_of_shOK plusAt cut e he a ha ?_⟩
      intro h0
      apply hne
      simp [lEvalC, h0, w8_cmp_zero, UKind.op, PX.pinch]
  | .conj T e, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      refine ⟨trivial, inWins_of_shOK plusAt cut e he a ha ?_⟩
      intro h0
      apply hne
      simp [lEvalC, h0, w8_cmp_zero, UKind.op]
  | .note m e, he, τ, hτ, hne => by
      by_cases hc : (stdPlanC cut).cut m = true
      · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at hτ
        subst hτ; exact trivial
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map] at hτ
        obtain ⟨w, -, a, ha, rfl⟩ := hτ
        refine ⟨trivial, inWins_of_shOK plusAt cut e he a ha ?_⟩
        intro h0
        apply hne
        simp [lEvalC, h0, w8_cmp_zero, UKind.op]
  | .word c s m sh, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := hτ
      have hfk := mem_choices_iff hf
      have hval : ∀ k, (f k).2 ∈ labelingsC (stdPlanC cut) (sh k) := by
        intro k
        obtain ⟨w, -, hw⟩ := List.mem_flatMap.1 (hfk k)
        obtain ⟨a, ha, he'⟩ := List.mem_map.1 hw
        rw [← he']
        exact ha
      refine ⟨inWins_of_shOK plusAt cut s he.1 a0 ha0 ?_, fun k =>
        inWins_of_shOK plusAt cut (sh k) (he.2 k) (f k).2 (hval k) ?_⟩
      · intro h0
        apply hne
        simp only [lEvalC, h0, w8_cmp_zero, w8_G_zero_seed, smul_zero]
      · intro h0
        apply hne
        simp only [lEvalC]
        rw [w8_G_zero_shell _ _ k (by simp only [h0, w8_cmp_zero]), smul_zero]
  | .shell σ c κ0 p n nums cs, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w0, hw0, a0, ha0, f, hf, rfl⟩ := hτ
      have hfk := mem_choices_iff hf
      have hval : ∀ k, (f k).2 ∈ labelingsC (stdPlanC cut) (cs k) := by
        intro k
        obtain ⟨w, -, hw⟩ := List.mem_flatMap.1 (hfk k)
        obtain ⟨a, ha, he'⟩ := List.mem_map.1 hw
        rw [← he']
        exact ha
      have hS0 : (stdPlanC cut).kidSites (.shell σ c κ0 p n nums cs) 0 = σ.S := rfl
      rw [hS0] at hw0
      obtain ⟨hz0, hz0'⟩ := w8_mem_pairs hw0
      obtain ⟨⟨B, hB, hSB⟩, hp, hcs⟩ := he
      -- the principal block is nonzero
      have hP : QPBXW.cmp σ.S w0.1 w0.2 (lEvalC a0) ≠ 0 := by
        intro h0
        apply hne
        simp only [lEvalC]
        rw [hS0, h0, map_zero]
      -- every connector block is nonzero
      have hC : ∀ k, lEvalC (f k).2 ≠ 0 := by
        intro k h0
        apply hne
        simp only [lEvalC]
        have hk0 : (κ0 * ∏ k, numF (nums k) (QPBXW.cmp (f k).1.1 (f k).1.2.1 (f k).1.2.2 (lEvalC (f k).2))) = 0 := by
          rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h0, w8_cmp_zero, w8_numF_zero]), mul_zero]
        rw [hk0, w8_shellHom_zero_ker]
      refine ⟨⟨w8_winsCover_node plusAt hz0 hz0' hB (hSB cut a0 ha0) hP,
          inWins_of_shOK plusAt cut p hp a0 ha0 ?_⟩, fun k =>
        inWins_of_shOK plusAt cut (cs k) (hcs k) (f k).2 (hval k) (hC k)⟩
      intro h0
      apply hP
      rw [h0, w8_cmp_zero]

/-! ## 4. The run: `ShInv` from the labeled J2 -/

/-- The diagonal part keeps the support. -/
theorem w8_supp_pinch {W : Finset (Fin L)} {X : Op L} (h : MFI.SupportedOn W X) :
    MFI.SupportedOn W (PX.pinch X) :=
  ImbrieModel.CrowdedRun.diagonal_supported h

theorem w8_supp_offd {W : Finset (Fin L)} {X : Op L} (h : MFI.SupportedOn W X) :
    MFI.SupportedOn W (X - PX.pinch X) :=
  h.sub (w8_supp_pinch h)

/-- `SuppL` passes to the off-diagonal part. -/
theorem SuppL.offd {W : Finset (Fin L)} {e : CEx L} (h : SuppL W e) : SuppL W (.offd e) := by
  intro cut a ha
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨w, -, b, hb, rfl⟩ := ha
  have hk : (stdPlanC cut).kidSites (.offd e) 0 = ∅ := rfl
  simp only [lEvalC, UKind.op, hk, w8_cmp_empty]
  exact w8_supp_offd (h cut b hb)

/-- **The labeled J2** of a ledger of expressions: every labeling of a record's expression is supported on the
record's booking sites; of a pending record's, on its base sites. -/
structure LJ2 {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, SuppL (Y.st.part.phys (Y.st.ord.entry i).book) (e.ord i)
  pend : ∀ q, SuppL (Y.st.part.phys (Y.st.pend.entry q).base) (e.pend q)

/-- Every expression of the ledger is `ShOK`. -/
structure ShInv {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, ShOK (e.ord i)
  pend : ∀ q, ShOK (e.pend q)
  atom : ∀ a, ShOK (e.atom a)

theorem shInv_start (Y : GState L) : ShInv (CExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

/-- A shell formed at the pass is `ShOK`: its principal is supported on the booking of its record, which lies in
every window (`book_sub_wins`). -/
theorem shOK_cshExC (h : ShInv e) (hL : LJ2 e) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    ShOK (cshExC P j e c i t) :=
  ⟨⟨Y.st.part.phys (Y.st.ord.entry i).book, fun I hI s hs => book_sub_wins P j Y i t I hI s hs,
    (hL.ord i).offd⟩, h.ord i, fun _ => h.atom _⟩

theorem shOK_cshellEx (h : ShInv e) (hL : LJ2 e) (x : Weak.AccIx P Y.st) : ShOK (cshellEx P j e x) :=
  shOK_cshExC P j h hL _ _ _

theorem shOK_cseedEx (h : ShInv e) (s : Weak.Seed P Y.st) : ShOK (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact trivial
  · exact h.ord i

theorem shOK_cwordEx (h : ShInv e) (hL : LJ2 e) (w : Weak.Word P Y.st) : ShOK (cwordEx P j e w) :=
  ⟨shOK_cseedEx P j h _, fun _ => shOK_cshellEx P j h hL _⟩

theorem shInv_pass (h : ShInv e) (hL : LJ2 e) : ShInv (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact shOK_cwordEx P j h hL w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact trivial
    · exact shOK_cwordEx P j h hL w.1
    · exact ⟨h.pend _, fun _ => shOK_cshellEx P j h hL _⟩
    · exact ⟨trivial, fun _ => shOK_cshellEx P j h hL _⟩
  atom := by
    rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1

end Pass

theorem shInv_step {Z : GState L} (g : GData Z) {e : CExP Z} (h : ShInv e) : ShInv (e.step g) where
  ord := by
    rintro (i | q)
    · exact h.ord i
    · exact h.pend q.1
  pend q := h.pend q.1
  atom := by
    rintro (a | τ)
    · exact h.atom a.1
    · exact trivial

/-- **`ShInv` along the canonical run**, given the labeled J2 at every clock. -/
theorem shInv_texCAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)
    (hL : ∀ j, LJ2 (texCAt F γ ω L j)) : ∀ j, ShInv (texCAt F γ ω L j)
  | 0 => shInv_start _
  | j + 1 => shInv_step _ (shInv_pass (F.Pr γ ω) j (shInv_texCAt F γ ω L hL j) (hL j))

/-- **The root is `ShOK`** (its principal is supported on the booking of `i`; its connectors are opaque). -/
theorem shOK_root (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (hL : ∀ j, LJ2 (texCAt F γ ω L j))
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    ShOK (texShellAtC F γ ω L j i t) :=
  ⟨⟨_, fun I hI s hs => book_sub_wins (F.Pr γ ω) j (F.runAt γ ω L j).1 i t I hI s hs, (hL j).ord i |>.offd⟩,
    (shInv_texCAt F γ ω L hL j).ord i, fun _ => trivial⟩

/-! ## 5. The frozen leaf and the reduction -/

section Family
variable (F : RuleFam) (γ : ℝ)

/-- **LABELED-J2 along the run (frozen leaf of W8 half 2)**: on the unit box, at every clock, every labeling
(canonical plan, every cut) of the expression of a record is supported on its booking sites, and of a pending
record on its base sites. Proved at every legal family in `QRM7W8d`. -/
def LJ2RunStmt : Prop :=
  ∀ (L : ℕ) (ω : Disorder), AJGood.UnitBox ω → ∀ j, LJ2 (texCAt F γ ω L j)

variable {F γ}

/-- **Half 2 of W8**: the labeled J2 gives `ActInWinsR` at every cut family. -/
theorem actInWinsR_of_LJ2 (h : LJ2RunStmt F γ) (cut : CutFam F γ) : ActInWinsR F γ cut := by
  intro L ω j i t hf τ hτ hne
  exact inWins_of_shOK (plusRun F γ ω L) (cut L ω j i t) _
    (shOK_root F γ ω L j (h L ω hf.1) i t) τ hτ hne

/-- **`ActWinR` from the labeled J2** (every cut family). -/
theorem actWinR_of_LJ2 (h : LJ2RunStmt F γ) (cut : CutFam F γ) : ActWinR F γ cut :=
  actWinR_of_inWins (actInWinsR_of_LJ2 h cut)

end Family

end QRM7
