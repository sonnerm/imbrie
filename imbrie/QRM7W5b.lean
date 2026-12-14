import imbrie.QRM7W5
import imbrie.QRL6V2H
import imbrie.QPRun
import imbrie.QPT2Cover
import imbrie.QXFinal3
import imbrie.PPDefs
import imbrie.QPBXTCCls

/-! # QRM7W5b · M7 W5 / D6: `CoreSepR` on the run at F3g

Round of 2026-12-09 (third M7 round). Log: `QR_M7_log.md` §13. New file.

**Index check (proved, §3).** The register's separation is `gap > sep (F.a b.k)` (`QRL6V2H.dich_of_ladm`) and at
F3g `F.a b.k = tgF b` *definitionally* (`FPar.ofReg`'s `a k` is the tag `a_{k+1}`, as `QRL6V2H.dhyp_F3g` uses).
So the separation is at the scale of the smaller TAG, and `CoreSepR` holds with the full `A`. The Fable review's
`A/2^p` loss would only arise if the separation were read at `a_{b.k}` of the paper indexing; it is not needed.

**§1 Pure.** `w5b_pack`: integer points pairwise `> g` apart in `[lo, hi]` number at most `1 + (hi − lo)/g`.
`w5b_gap_le`: `gap B B' ≤ |B.lo − B'.lo|`.

**§2 Abstract core separation.** `w5b_coreSepB`: from a span bound (every core's left end in an interval of length
`R′ ≤ C_R n`), the one-root-cell property of every birth, and the tag-ordered dichotomy (nest, or
`gap > A·tg^p`), `CoreSepB` holds with `cb b := ρ (B_b.lo)`, `M_P := max tag in P`. Only the max tag per cell is
used (several cores per root cell are allowed: YSP shape).

**§3 F3g.** `coreSepR_F3g_of`: `CoreSepR (F3g …) γ A p C_R` at the F3g register constants from three named leaves
(re-frozen 2026-12-09, clip-to-Λ: `BirthCellR` is for sites `y < L` only; the unconditional `coreSepR_F3g` is in
`QRM7CS`, from `birthCellR_F3g`, `birthLoLtR_F3g` of `QRM7BC` and `histSpanR_F3g`):
* `BirthCellR` (shared side lemma with W11 and L6c: every cell site `y < L` of a birth lies in one root cell);
* `BirthLoLtR` (`B.lo < L`);
* `HistSpanR C_R` (the left ends of the local history's cores lie in an interval of length `≤ C_R n`).
The dichotomy itself is the proved `QRL6V2H.dich_of_ladm` at `ladm_histF`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cover QXFinal3

namespace QRM7

open PP PX.FH QPBXTCCls

/-! ## 1. Pure packing -/

/-- **Packing on a line**: integer points in `[lo, hi]`, pairwise more than `g` apart: `(#S − 1)·g ≤ hi − lo`. -/
theorem w5b_pack_aux {g : ℝ} (S : Finset ℤ) :
    ∀ {lo hi : ℝ}, S.Nonempty → (∀ x ∈ S, lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ hi) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → g < |(x : ℝ) - y|) → ((S.card : ℝ) - 1) * g ≤ hi - lo := by
  induction S using Finset.induction_on_max with
  | empty => intro lo hi h; exact absurd h Finset.not_nonempty_empty
  | insert a s hlt ih =>
    intro lo hi _ hb hd
    have haS : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem haS]
    have ha := hb a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · norm_num
      linarith [ha.1, ha.2]
    · set m := s.max' hs
      have hm : m ∈ s := s.max'_mem hs
      have hb' : ∀ x ∈ s, lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ m := fun x hx =>
        ⟨(hb x (Finset.mem_insert_of_mem hx)).1, by exact_mod_cast s.le_max' x hx⟩
      have hd' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g < |(x : ℝ) - y| := fun x hx y hy =>
        hd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      have h1 := ih hs hb' hd'
      have hma : m < a := hlt m hm
      have h2 : g < |(a : ℝ) - m| := hd a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm)
        (ne_of_gt hma)
      have hma' : (m : ℝ) < a := by exact_mod_cast hma
      rw [abs_of_pos (by linarith)] at h2
      push_cast
      nlinarith [ha.2]

theorem w5b_pack {g lo hi : ℝ} (hg : 0 < g) (hlh : lo ≤ hi) (S : Finset ℤ)
    (hb : ∀ x ∈ S, lo ≤ (x : ℝ) ∧ (x : ℝ) ≤ hi)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g < |(x : ℝ) - y|) : (S.card : ℝ) ≤ 1 + (hi - lo) / g := by
  have h0 : 0 ≤ (hi - lo) / g := div_nonneg (by linarith) hg.le
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  · have h := w5b_pack_aux S hs hb hd
    have h2 : (S.card : ℝ) - 1 ≤ (hi - lo) / g := (le_div_iff₀ hg).mpr h
    linarith

/-- The gap of two intervals is at most the distance of their left ends. -/
theorem w5b_gap_le (B B' : Iv) : (B.gap B' : ℤ) ≤ |B.lo - B'.lo| := by
  have h1 := B.le
  have h2 := B'.le
  have hg : (B.gap B' : ℤ) = max 0 (max B.lo B'.lo - min B.hi B'.hi - 1) := by
    unfold Iv.gap; rw [Int.toNat_of_nonneg (le_max_left _ _)]
  rw [hg]
  rcases le_total B.lo B'.lo with h | h
  · rw [abs_of_nonpos (by linarith)]
    refine max_le (by linarith) ?_
    rw [max_eq_right h]
    have : B.lo ≤ min B.hi B'.hi := le_min h1 (le_trans h h2)
    linarith
  · rw [abs_of_nonneg (by linarith)]
    refine max_le (by linarith) ?_
    rw [max_eq_left h]
    have : B'.lo ≤ min B.hi B'.hi := le_min (le_trans h h1) h2
    linarith

/-! ## 2. Abstract core separation -/

section Abs
variable {H : List BirthRec} {ρ : ℕ → ℕ} {tg : BirthRec → ℕ}

/-- The root cell of a birth: the cell of its core's left end. -/
def w5b_cb (ρ : ℕ → ℕ) (b : BirthRec) : ℕ := ρ b.B.lo.toNat

/-- The largest tag of a birth in the root cell `P`. -/
def w5b_M (H : List BirthRec) (ρ : ℕ → ℕ) (tg : BirthRec → ℕ) (P : ℕ) : ℕ :=
  (H.toFinset.filter fun b => w5b_cb ρ b = P).sup tg

/-- A representative of the cell `P`: a birth of `P` of the largest tag. -/
def w5b_rep (H : List BirthRec) (ρ : ℕ → ℕ) (tg : BirthRec → ℕ) (P : ℕ) : BirthRec :=
  if h : ∃ b ∈ H, w5b_cb ρ b = P ∧ tg b = w5b_M H ρ tg P then h.choose else ⟨0, ⟨0, 0, le_rfl⟩,
    ⟨0, 0, le_rfl⟩, ⟨0, 0, le_rfl⟩⟩

theorem w5b_rep_spec {P : ℕ} (hM : 1 ≤ w5b_M H ρ tg P) :
    w5b_rep H ρ tg P ∈ H ∧ w5b_cb ρ (w5b_rep H ρ tg P) = P ∧ tg (w5b_rep H ρ tg P) = w5b_M H ρ tg P := by
  have hne : (H.toFinset.filter fun b => w5b_cb ρ b = P).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    unfold w5b_M at hM
    rw [hc, Finset.sup_empty] at hM
    exact absurd hM (by norm_num)
  obtain ⟨b, hb, he⟩ := Finset.exists_mem_eq_sup _ hne tg
  obtain ⟨hbH, hbP⟩ := Finset.mem_filter.mp hb
  have h : ∃ b ∈ H, w5b_cb ρ b = P ∧ tg b = w5b_M H ρ tg P :=
    ⟨b, List.mem_toFinset.mp hbH, hbP, he.symm⟩
  unfold w5b_rep
  split_ifs
  exact h.choose_spec

/-- **Core separation from a span, the one-cell property and the tag-ordered dichotomy.** -/
theorem w5b_coreSepB {L : ℕ} {n : ℕ} {A p CR R' lo0 : ℝ} (hA : 0 < A) (hp : 0 < p) (hR0 : 0 ≤ R') (hRn : R' ≤ CR * n)
    (hspan : ∀ b ∈ H, lo0 ≤ (b.B.lo : ℝ) ∧ (b.B.lo : ℝ) ≤ lo0 + R')
    (hlo : ∀ b ∈ H, b.B.lo < (L : ℤ))
    (hcell : ∀ b ∈ H, ∀ y : ℤ, InCell b y → y < (L : ℤ) → ρ y.toNat = w5b_cb ρ b)
    (hdich : ∀ b ∈ H, ∀ b' ∈ H, b ≠ b' → tg b ≤ tg b' →
      b.B.Sub b'.B ∨ A * (tg b : ℝ) ^ p < (b.B.gap b'.B : ℝ)) :
    CoreSepB L H ρ tg n A p CR := by
  refine ⟨(H.map (w5b_cb ρ)).toFinset, w5b_cb ρ, w5b_M H ρ tg, R', hR0, hRn, ?_, ?_⟩
  · intro b hb
    refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hb), ?_, fun y hy hyL => hcell b hb y hy hyL⟩
    exact Finset.le_sup (f := tg) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, rfl⟩)
  · intro t ht
    set St := ((H.map (w5b_cb ρ)).toFinset).filter fun P => t ≤ w5b_M H ρ tg P
    set f : ℕ → ℤ := fun P => (w5b_rep H ρ tg P).B.lo
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hg : 0 < A * (t : ℝ) ^ p := mul_pos hA (Real.rpow_pos_of_pos (by linarith) _)
    have hspec : ∀ P ∈ St, _ := fun P hP => w5b_rep_spec (H := H) (ρ := ρ) (tg := tg) (P := P)
      (le_trans ht (Finset.mem_filter.mp hP).2)
    have hsep : ∀ P ∈ St, ∀ P' ∈ St, P ≠ P' → A * (t : ℝ) ^ p < |((f P : ℤ) : ℝ) - f P'| := by
      intro P hP P' hP' hne
      obtain ⟨hb, hcP, htP⟩ := hspec P hP
      obtain ⟨hb', hcP', htP'⟩ := hspec P' hP'
      have htb : t ≤ tg (w5b_rep H ρ tg P) := htP ▸ (Finset.mem_filter.mp hP).2
      have htb' : t ≤ tg (w5b_rep H ρ tg P') := htP' ▸ (Finset.mem_filter.mp hP').2
      -- the generic step, for an ordered pair of representatives
      have key : ∀ b ∈ H, ∀ b' ∈ H, w5b_cb ρ b ≠ w5b_cb ρ b' → t ≤ tg b → tg b ≤ tg b' →
          A * (t : ℝ) ^ p < |((b.B.lo : ℤ) : ℝ) - b'.B.lo| := by
        intro b hbH b' hb'H hc htb hle
        have hbb : b ≠ b' := fun h => hc (h ▸ rfl)
        rcases hdich b hbH b' hb'H hbb hle with hs | hgap
        · exfalso
          apply hc
          have hy : InCell b' b.B.lo := Or.inr ⟨hs.1, le_trans b.B.le hs.2⟩
          exact hcell b' hb'H b.B.lo hy (hlo b hbH)
        · have h1 : A * (t : ℝ) ^ p ≤ A * (tg b : ℝ) ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by exact_mod_cast htb) hp.le) hA.le
          have h2 : ((b.B.gap b'.B : ℤ) : ℝ) ≤ ((|b.B.lo - b'.B.lo| : ℤ) : ℝ) := by
            exact_mod_cast w5b_gap_le b.B b'.B
          push_cast at h2
          linarith
      rcases le_total (tg (w5b_rep H ρ tg P)) (tg (w5b_rep H ρ tg P')) with hle | hle
      · exact key _ hb _ hb' (by rw [hcP, hcP']; exact hne) htb hle
      · have := key _ hb' _ hb (by rw [hcP, hcP']; exact Ne.symm hne) htb' hle
        rwa [abs_sub_comm] at this
    have hinj : Set.InjOn f St := by
      intro P hP P' hP' he
      by_contra hne
      have := hsep P hP P' hP' hne
      rw [show f P = f P' from he, sub_self, abs_zero] at this
      linarith
    have hcard : (St.card : ℝ) = ((St.image f).card : ℝ) := by
      rw [Finset.card_image_of_injOn hinj]
    have hpk := w5b_pack hg (by linarith) (St.image f) (lo := lo0) (hi := lo0 + R') (by
        intro x hx
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
        exact hspan _ (hspec P hP).1) (by
        intro x hx y hy hxy
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hy
        exact hsep P hP P' hP' (fun h => hxy (h ▸ rfl)))
    rw [hcard]
    refine hpk.trans (le_of_eq ?_)
    rw [Real.rpow_neg (by linarith)]
    field_simp
    ring

end Abs

/-! ## 3. F3g -/

section Run
variable (F : RuleFam) (γ : ℝ)

/-- **BIRTH-CELL (leaf; shared with W11 and L6c)**: at a capped shell, every cell site of a birth of `histF` lies
in the root cell of its core's left end. -/
def BirthCellR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ b ∈ histF F γ L ω j i, ∀ y : ℤ, InCell b y → y < (L : ℤ) →
        QUY1Tree.rootCell (St F γ ω L j) y.toNat = QUY1Tree.rootCell (St F γ ω L j) b.B.lo.toNat

/-- **Birth cores meet `Λ` from the left** (`B.lo < L`; follows from `B ∩ Λ ≠ ∅`, proved in `QRM7BC`
as `birthLoLtR_F3g`). -/
def BirthLoLtR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ b ∈ histF F γ L ω j i, b.B.lo < (L : ℤ)

/-- **HIST-SPAN (leaf)**: at a capped shell, the left ends of the cores of `histF` lie in an interval of length
`R′ ≤ C_R n`. -/
def HistSpanR (CR : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∃ lo0 R' : ℝ, 0 ≤ R' ∧ R' ≤ CR * grade F γ ω L j i ∧
        ∀ b ∈ histF F γ L ω j i, lo0 ≤ (b.B.lo : ℝ) ∧ (b.B.lo : ℝ) ≤ lo0 + R'

variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] {P : DisorderLaw} {q : Par} {γ}

/-- **The tag-ordered dichotomy at F3g** (from `QRL6V2H.dich_of_ladm`, at the full `A`): two distinct births of
`histF` with `tg b ≤ tg b'` nest, or `gap > A·(tg b)^p`. -/
theorem w5b_dich_F3g (hγ : (F3g Crec P q).InRange γ) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (i : (St (F3g Crec P q) γ ω L j).ord.idx) :
    ∀ b ∈ histF (F3g Crec P q) γ L ω j i, ∀ b' ∈ histF (F3g Crec P q) γ L ω j i, b ≠ b' →
      tgF (F3g Crec P q) γ b ≤ tgF (F3g Crec P q) γ b' →
      b.B.Sub b'.B ∨ (F3g Crec P q).par.A * (tgF (F3g Crec P q) γ b : ℝ) ^ (F3g Crec P q).par.p <
        (b.B.gap b'.B : ℝ) := by
  have hL := QPPiv9b.ladm_histF (QXFinal.legal_X P.densityBound hγ) hω L j (key (F3g Crec P q) γ ω L j i)
  have htg : ∀ b, tgF (F3g Crec P q) γ b = QRYC.aFg Crec P q b.k := fun _ => rfl
  intro b hH b' hH' hne htle
  have hk : b.k ≤ b'.k := by
    by_contra hc
    have := I1Geom.a_strictMono (F3g Crec P q).par (show b'.k + 1 < b.k + 1 by omega)
    rw [htg, htg] at htle
    exact absurd htle (by show ¬ (F3g Crec P q).par.a (b.k + 1) ≤ (F3g Crec P q).par.a (b'.k + 1); omega)
  rcases QRL6V2H.dich_of_ladm hL (I1HistAdm.ofReg_mono _) QRL6V2H.sep_mono_F3g b hH b' hH' hne hk with
    hs | hg
  · exact Or.inl hs
  · right
    have e : (FPar.ofReg (F3g Crec P q).par).sep ((FPar.ofReg (F3g Crec P q).par).a b.k) =
        ⌊(F3g Crec P q).par.A * ((tgF (F3g Crec P q) γ b : ℕ) : ℝ) ^ (F3g Crec P q).par.p⌋₊ := rfl
    rw [e] at hg
    have h1 := Nat.lt_floor_add_one ((F3g Crec P q).par.A *
      ((tgF (F3g Crec P q) γ b : ℕ) : ℝ) ^ (F3g Crec P q).par.p)
    have h2 : ((⌊(F3g Crec P q).par.A * ((tgF (F3g Crec P q) γ b : ℕ) : ℝ) ^ (F3g Crec P q).par.p⌋₊ : ℕ) : ℝ)
        + 1 ≤ (b.B.gap b'.B : ℝ) := by exact_mod_cast hg
    linarith

/-- **`CoreSepR` at F3g** with the register's `A = 10^16` and `p`, from `BirthCellR` and `HistSpanR`. -/
theorem coreSepR_F3g_of (hγ : (F3g Crec P q).InRange γ) {CR : ℝ} (hC : BirthCellR (F3g Crec P q) γ)
    (hLo : BirthLoLtR (F3g Crec P q) γ)
    (hS : HistSpanR (F3g Crec P q) γ CR) :
    CoreSepR (F3g Crec P q) γ (F3g Crec P q).par.A (F3g Crec P q).par.p CR := by
  intro L ω j i t hf
  obtain ⟨lo0, R', hR0, hRn, hsp⟩ := hS L ω j i t hf
  have hA : 0 < (F3g Crec P q).par.A := by rw [QRYC.F3_Ag]; norm_num
  have hp : 0 < (F3g Crec P q).par.p := by linarith [(F3g Crec P q).par.p_gt]
  exact w5b_coreSepB hA hp hR0 hRn hsp (fun b hb => hLo L ω j i t hf b hb)
    (fun b hb y hy hyL => hC L ω j i t hf b hb y hy hyL)
    (w5b_dich_F3g hγ hf.1 L j i)

/-- **The consumer form at F3g**: `Σ_P min(n, M_P) ≤ (1 + p/(p−1)·C_R/A) n` with `A = 10^16`. -/
theorem coreSum_F3g_of (hγ : (F3g Crec P q).InRange γ) {CR : ℝ} (hC : BirthCellR (F3g Crec P q) γ)
    (hLo : BirthLoLtR (F3g Crec P q) γ)
    (hS : HistSpanR (F3g Crec P q) γ CR) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P q) γ ω L j).ord.idx} {t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P q) γ L ω j i t) :
    ∃ (Pc : Finset ℕ) (cb : BirthRec → ℕ) (M : ℕ → ℕ),
      (∀ b ∈ histF (F3g Crec P q) γ L ω j i, cb b ∈ Pc ∧ tgF (F3g Crec P q) γ b ≤ M (cb b) ∧
        ∀ y : ℤ, InCell b y → y < (L : ℤ) → QUY1Tree.rootCell (St (F3g Crec P q) γ ω L j) y.toNat = cb b) ∧
      ∑ Q ∈ Pc, (min (grade (F3g Crec P q) γ ω L j i) (M Q) : ℝ) ≤
        (1 + (F3g Crec P q).par.p / ((F3g Crec P q).par.p - 1) * CR / 10 ^ 16) *
          grade (F3g Crec P q) γ ω L j i := by
  have h := coreSepR_sum (F := F3g Crec P q) (γ := γ) (F3g Crec P q).par.p_gt
    (by rw [QRYC.F3_Ag]; norm_num) (coreSepR_F3g_of hγ hC hLo hS) hf
  rwa [QRYC.F3_Ag] at h

end Run

end QRM7
