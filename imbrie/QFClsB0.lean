import imbrie.QFClsNES
import imbrie.QPBXMEx
import imbrie.QPBXRec
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXWO
import imbrie.QPClsWinChk
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QRM7W8
import imbrie.QRM7W8b
import imbrie.QRM7W8d
import imbrie.QXFinal3

/-! # QFClsB0 · B0′ (`ActNonemptyStmt`) at F3g

QA workflow, lead `cls`, round 2, worker `cls-r2-b0`. Log: `QF_CLS_cls-r2-b0.md`. New file.

Term level: `ShOKO` = `ShOK` plus, at every shell node, a principal `.offd p'` and booking set `B ⊆ σ.S`.
Under `ShOKO`, a labeling with nonzero value has every shell row with nonempty active set
(`actNE_of_shOKO`). Run level: `ShInvO` along the run, root `ShOKO`; then `actNonempty_F3g`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW QPRun QPBXM QPBXW QPT2Cat QPT2Cover QPBXT QPBXTC QPBXTCStop QXFinal3

namespace QFClsB0

open CLEx QPBXTCCert QPBXTCCertYC QPClsWin QRM7

variable {L : ℕ}

/-- A binary configuration site: two different values both different from a third are impossible. -/
theorem fin2_aux (a b p : Fin 2) (h : a ≠ b) (hp : a ≠ p) : b = p := by
  revert a b p; decide

/-- A differing site is an active site of the pair. -/
theorem diffZ_of_ne (p z z' : Config L) (s : Fin L) (h : z s ≠ z' s) : DiffZ p z z' ((s : ℕ) : ℤ) := by
  have hinj : ∀ s' : Fin L, ((s' : ℕ) : ℤ) = ((s : ℕ) : ℤ) → s' = s := by
    intro s' hs'
    exact Fin.ext (by exact_mod_cast hs')
  by_cases hz : z s = p s
  · right
    have hz' : z' s ≠ p s := fun h' => h (hz.trans h'.symm)
    refine ⟨⟨s, hz', rfl⟩, ?_⟩
    rintro ⟨s', hs', he⟩
    have := hinj s' he
    subst this
    exact hs' hz
  · left
    have hz' : z' s = p s := fin2_aux _ _ _ h hz
    refine ⟨⟨s, hz, rfl⟩, ?_⟩
    rintro ⟨s', hs', he⟩
    have := hinj s' he
    subst this
    exact hs' hz'

/-- **Node-level B0′**: a nonzero block of a diagonal-free operator supported on a booking `B ⊆ σ.S` inside
every window has every row nonempty-active. -/
theorem node_act_ne {σ : SInfo L} (plusAt : ℕ → Config L) {z0 z0' : Config L}
    (hz0 : z0 ∈ labs σ.S) (hz0' : z0' ∈ labs σ.S) {X : Op L} {B : Finset (Fin L)} (hBS : B ⊆ σ.S)
    (hB : ∀ I ∈ σ.wins, ∀ s ∈ B, I.lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ I.hi)
    (hX : MFI.SupportedOn B X) (hdiag : ∀ u, X u u = 0) (hne : QPBXW.cmp σ.S z0 z0' X ≠ 0) :
    ∀ I ∈ σ.wins, (act (rowAt σ plusAt z0 z0' I)).Nonempty := by
  intro I hI
  obtain ⟨u, v, hu, hv, huv⟩ := w8_cmp_ne hne
  have key : ∃ s : Fin L, z0 s ≠ z0' s := by
    by_contra hall
    push Not at hall
    apply huv
    have heq : u = v := by
      funext s
      by_cases hs : s ∈ σ.S
      · rw [hu s hs, hv s hs, hall s]
      · by_contra hne'
        exact huv (QPBXCarry.entry_eq_zero hX s (fun hB' => hs (hBS hB')) u v hne')
    subst heq
    exact hdiag u
  obtain ⟨s, hs⟩ := key
  have hsB : s ∈ B := by
    by_contra hsB
    have hsS : s ∈ σ.S := by
      by_contra hsS
      exact hs ((w8_labs_off hz0 hsS).trans (w8_labs_off hz0' hsS).symm)
    apply huv
    apply QPBXCarry.entry_eq_zero hX s hsB u v
    rw [hu s hsS, hv s hsS]
    exact hs
  refine ⟨((s : ℕ) : ℤ), ?_⟩
  rw [mem_act_rowAt]
  exact ⟨diffZ_of_ne _ _ _ s hs, hB I hI s hsB⟩


/-! ## 2. The term invariant `ShOKO` -/

/-- `ShOK` with the principal of each shell node an `.offd` and its booking `B` inside `σ.S`. -/
def ShOKO : CEx L → Prop
  | .tex _ => True
  | .leaf _ _ => True
  | .res .. => True
  | .pinch e => ShOKO e
  | .offd e => ShOKO e
  | .conj _ e => ShOKO e
  | .note _ e => ShOKO e
  | .word _ s _ sh => ShOKO s ∧ ∀ k, ShOKO (sh k)
  | .shell σ _ _ p _ _ cs =>
      (∃ (B : Finset (Fin L)) (p' : CEx L), p = .offd p' ∧ B ⊆ σ.S ∧
        (∀ I ∈ σ.wins, ∀ s ∈ B, I.lo ≤ ((s : ℕ) : ℤ) ∧ ((s : ℕ) : ℤ) ≤ I.hi) ∧ SuppL B p) ∧
        ShOKO p ∧ ∀ k, ShOKO (cs k)

/-- Every labeling of an `.offd` has zero diagonal. -/
theorem lEvalC_offd_diag (cut : Note L → Bool) (p' : CEx L) :
    ∀ a0 ∈ labelingsC (stdPlanC cut) (.offd p'), ∀ u, lEvalC a0 u u = 0 := by
  intro a0 ha u
  simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨w, -, b, hb, rfl⟩ := ha
  have hk : (stdPlanC cut).kidSites (.offd p') 0 = ∅ := rfl
  simp only [lEvalC, UKind.op, hk, w8_cmp_empty]
  simp [PX.pinch, Matrix.sub_apply, Matrix.diagonal_apply_eq]

/-- **B0′ at the term level**: under `ShOKO`, a labeling with nonzero value has every row of every shell
node nonempty-active. -/
theorem actNE_of_shOKO (plusAt : ℕ → Config L) (val : KRow → ℝ) (cut : Note L → Bool) :
    ∀ e : CEx L, ShOKO e → ∀ τ ∈ labelingsC (stdPlanC cut) e, lEvalC τ ≠ 0 →
      ∀ p ∈ shellRows plusAt val (toL τ), ∀ h ∈ p.2, (act h).Nonempty
  | .tex _, _, τ, hτ, _ => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ
      intro p hp; simp [CLEx.toL, shellRows] at hp
  | .leaf _ _, _, τ, hτ, _ => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ
      intro p hp; simp [CLEx.toL, shellRows] at hp
  | .res .., _, τ, hτ, _ => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ
      intro p hp; simp [CLEx.toL, shellRows] at hp
  | .pinch e, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      intro p hp
      simp only [CLEx.toL, shellRows, List.append_nil] at hp
      refine actNE_of_shOKO plusAt val cut e he a ha ?_ p hp
      intro h0
      apply hne
      simp [lEvalC, h0, w8_cmp_zero, UKind.op, PX.pinch]
  | .offd e, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      intro p hp
      simp only [CLEx.toL, shellRows, List.append_nil] at hp
      refine actNE_of_shOKO plusAt val cut e he a ha ?_ p hp
      intro h0
      apply hne
      simp [lEvalC, h0, w8_cmp_zero, UKind.op, PX.pinch]
  | .conj T e, he, τ, hτ, hne => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at hτ
      obtain ⟨w, -, a, ha, rfl⟩ := hτ
      intro p hp
      simp only [CLEx.toL, shellRows, List.append_nil] at hp
      refine actNE_of_shOKO plusAt val cut e he a ha ?_ p hp
      intro h0
      apply hne
      simp [lEvalC, h0, w8_cmp_zero, UKind.op]
  | .note m e, he, τ, hτ, hne => by
      by_cases hc : (stdPlanC cut).cut m = true
      · simp only [labelingsC, hc, ↓reduceIte, List.mem_singleton] at hτ
        subst hτ
        intro p hp; simp [CLEx.toL, shellRows] at hp
      · simp only [labelingsC, hc, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
          List.mem_map] at hτ
        obtain ⟨w, -, a, ha, rfl⟩ := hτ
        intro p hp
        simp only [CLEx.toL, shellRows, List.append_nil] at hp
        refine actNE_of_shOKO plusAt val cut e he a ha ?_ p hp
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
      intro p hp
      simp only [CLEx.toL, shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn] at hp
      rcases hp with hp | ⟨l, ⟨k, rfl⟩, hp⟩
      · refine actNE_of_shOKO plusAt val cut s he.1 a0 ha0 ?_ p hp
        intro h0
        apply hne
        simp only [lEvalC, h0, w8_cmp_zero, w8_G_zero_seed, smul_zero]
      · refine actNE_of_shOKO plusAt val cut (sh k) (he.2 k) (f k).2 (hval k) ?_ p hp
        intro h0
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
      obtain ⟨⟨B, p', hpeq, hBS, hB, hSB⟩, hp, hcs⟩ := he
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
      have hdiag : ∀ u, lEvalC a0 u u = 0 := by
        have ha0' : a0 ∈ labelingsC (stdPlanC cut) (.offd p') := hpeq ▸ ha0
        exact lEvalC_offd_diag cut p' a0 ha0'
      have hnode := node_act_ne plusAt hz0 hz0' hBS hB (hSB cut a0 ha0) hdiag hP
      have hP0 : lEvalC a0 ≠ 0 := by
        intro h0
        apply hP
        rw [h0, w8_cmp_zero]
      intro q hq
      simp only [CLEx.toL, shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn,
        List.mem_singleton] at hq
      rcases hq with (hq | rfl) | ⟨l, ⟨k, rfl⟩, hq⟩
      · exact actNE_of_shOKO plusAt val cut p hp a0 ha0 hP0 q hq
      · intro h hh
        obtain ⟨I, hI, rfl⟩ := List.mem_map.mp (QPBXTCRows.mem_mtrans val _ h hh)
        exact hnode I hI
      · exact actNE_of_shOKO plusAt val cut (cs k) (hcs k) (f k).2 (hval k) (hC k) q hq

/-! ## 3. The run: `ShInvO` -/

/-- Every expression of the ledger is `ShOKO`. -/
structure ShInvO {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, ShOKO (e.ord i)
  pend : ∀ q, ShOKO (e.pend q)
  atom : ∀ a, ShOKO (e.atom a)

theorem shInvO_start (Y : GState L) : ShInvO (CExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

/-- The booking of a record lies in its shell's site set. -/
theorem phys_book_sub_S (Y : GState L) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    Y.st.part.phys (Y.st.ord.entry i).book ⊆ (QPBXT.sinfo P j Y i t).S := by
  intro s hs
  show s ∈ QLWin.winS _ _ _ _
  rw [QLWin.mem_winS]
  have h := I1RPShell.lohi_of_mem (Y.st.part.mem_phys.mp hs)
  exact ⟨by omega, by omega⟩

theorem shOKO_cshExC (h : ShInvO e) (hL : LJ2 e) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    ShOKO (cshExC P j e c i t) :=
  ⟨⟨Y.st.part.phys (Y.st.ord.entry i).book, e.ord i, rfl, phys_book_sub_S P j Y i t,
    fun I hI s hs => book_sub_wins P j Y i t I hI s hs, (hL.ord i).offd⟩, h.ord i, fun _ => h.atom _⟩

theorem shOKO_cshellEx (h : ShInvO e) (hL : LJ2 e) (x : Weak.AccIx P Y.st) : ShOKO (cshellEx P j e x) :=
  shOKO_cshExC P j h hL _ _ _

theorem shOKO_cseedEx (h : ShInvO e) (s : Weak.Seed P Y.st) : ShOKO (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · exact trivial
  · exact h.ord i

theorem shOKO_cwordEx (h : ShInvO e) (hL : LJ2 e) (w : Weak.Word P Y.st) : ShOKO (cwordEx P j e w) :=
  ⟨shOKO_cseedEx P j h _, fun _ => shOKO_cshellEx P j h hL _⟩

theorem shInvO_pass (h : ShInvO e) (hL : LJ2 e) : ShInvO (e.pass P j) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact shOKO_cwordEx P j h hL w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact trivial
    · exact shOKO_cwordEx P j h hL w.1
    · exact ⟨h.pend _, fun _ => shOKO_cshellEx P j h hL _⟩
    · exact ⟨trivial, fun _ => shOKO_cshellEx P j h hL _⟩
  atom := by
    rintro (a | i)
    · exact h.atom a
    · exact h.ord i.1

end Pass

theorem shInvO_step {Z : GState L} (g : GData Z) {e : CExP Z} (h : ShInvO e) : ShInvO (e.step g) where
  ord := by
    rintro (i | q)
    · exact h.ord i
    · exact h.pend q.1
  pend q := h.pend q.1
  atom := by
    rintro (a | τ)
    · exact h.atom a.1
    · exact trivial

/-- **`ShInvO` along the canonical run**, given the labeled J2 at every clock. -/
theorem shInvO_texCAt (F : RuleFam) (γ : ℝ) (ω : Disorder) (L : ℕ)
    (hL : ∀ j, LJ2 (texCAt F γ ω L j)) : ∀ j, ShInvO (texCAt F γ ω L j)
  | 0 => shInvO_start _
  | j + 1 => shInvO_step _ (shInvO_pass (F.Pr γ ω) j (shInvO_texCAt F γ ω L hL j) (hL j))

/-- **The root is `ShOKO`.** -/
theorem shOKO_root (F : RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (hL : ∀ j, LJ2 (texCAt F γ ω L j))
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    ShOKO (texShellAtC F γ ω L j i t) :=
  ⟨⟨_, _, rfl, phys_book_sub_S (F.Pr γ ω) j (F.runAt γ ω L j).1 i t,
    fun I hI s hs => book_sub_wins (F.Pr γ ω) j (F.runAt γ ω L j).1 i t I hI s hs,
    (hL j).ord i |>.offd⟩,
    (shInvO_texCAt F γ ω L hL j).ord i, fun _ => trivial⟩

/-! ## 4. The frozen statement from `LJ2RunStmt` and at F3g -/

section Family
variable (F : RuleFam) (γ : ℝ)

/-- **B0′ from the labeled J2.** -/
theorem actNonempty_of_LJ2 (h : LJ2RunStmt F γ) (cut : CutFam F γ) :
    QFClsNES.ActNonemptyStmt F γ cut := by
  intro L ω j i t hf τ hτ hne x hx
  unfold tagF tagged at hx
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨hh, hhm, rfl⟩ := List.mem_map.1 hx
  exact actNE_of_shOKO (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (cut L ω j i t) _
    (shOKO_root F γ ω L j (h L ω hf.1) i t) τ hτ hne p hp hh hhm

end Family

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **B0′ at F3g, every cut family.** -/
theorem actNonempty_F3g (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ)
    (cut : QPBXTCStop.CutFam (F3g Crec P q) γ) : QFClsNES.ActNonemptyStmt (F3g Crec P q) γ cut :=
  actNonempty_of_LJ2 _ _ (QRM7.lj2Run_of_legal (QUDRFin.legal_F3g P q hγ)) cut

/-- **Corollary**: every tagged row of a surviving term of a capped shell has nonempty activity, in the
form of `rowsAt`: for `x ∈ tagF ω τ` and `h ∈ rowsAt (tagF ω τ) x.1`, `(act h).Nonempty`. -/
theorem act_nonempty_of_rowsAt (P : DisorderLaw) (q : QXFinal3.Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) (cut : QPBXTCStop.CutFam (F3g Crec P q) γ)
    (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
    (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx) (hf : CapFail (F3g Crec P q) γ L ω j i t)
    (τ : CLEx L) (hτ : τ ∈ ltYCx (F3g Crec P q) γ cut L ω j i t) (hne : lEvalC τ ≠ 0)
    (x : SInfo L × KRow) (_hx : x ∈ tagF (F := F3g Crec P q) (γ := γ) ω τ)
    (h : KRow) (hh : h ∈ QPBXTCCls.rowsAt (tagF (F := F3g Crec P q) (γ := γ) ω τ) x.1) :
    (act h).Nonempty := by
  unfold QPBXTCCls.rowsAt at hh
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hh
  obtain ⟨hy1, -⟩ := List.mem_filter.1 hy
  exact actNonempty_F3g (Crec := Crec) P q hγ cut L ω j i t hf τ hτ hne y hy1

end F3g

end QFClsB0
