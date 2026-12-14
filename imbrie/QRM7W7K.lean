import imbrie.QRM7W7G
import imbrie.QRL6A
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsCRun
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QRL6
import imbrie.QUBxTree
import imbrie.QRL6V2CLink
import imbrie.QPBXTCLinkCore
import imbrie.QPBXTCLinkRun

/-! # QRM7W7K · M7 W7 with a grade constant `K` (grade ≤ K · mass at the charged position)

New file; no existing file edited. `ZspanFamRK` is `ZspanFamR` with `gr ≤ K · msub`; `budZspanR_of_famK` is
`budZspanR_of_fam` with the cap and the total grade multiplied by `K`:
`K W + 2/P₀ · 3 K W ≤ 4 C_ch q₀`. At `kTg`, `K = 4`, `W = 3/20`: `0.6133 ≤ 0.8211` (`kTg_zspan_rowK`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH QPBXTC.CLEx QPBXTCCertYC
  QUY2Erase QPBXTCCls QPClsWin QRL6

section FamK
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (k : YConsts)

/-- `ZspanFamR` with `gr ≤ K · msub`. -/
def ZspanFamRK (cls : YClassR F γ) (W K : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ (Fs : Finset (List ℕ)) (pos : Fin (tagF (F := F) (γ := γ) ω τ).length → List ℕ),
          (∀ x ∈ clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) .zspan,
            pos x ∈ Fs ∧ (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤
              K * QUY1Tree.msub (QPBXY.rootT F γ L ω j i) (pos x)) ∧
          (∀ f ∈ Fs, ((clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) .zspan).filter
            fun x => pos x = f).card ≤ 3) ∧
          (QUY1Tree.wMass (QPBXY.rootT F γ L ω j i) Fs : ℝ) ≤ W * grade F γ ω L j i

variable {F γ cut k}

/-- **The zero-span clause from the charging with constant `K`**: `K W + 6 K W / P₀ ≤ 4 C_ch q₀`. -/
theorem budZspanR_of_famK {cls : YClassR F γ} {W K : ℝ} (hP : 1 ≤ k.P0) (hW0 : 0 ≤ W) (hK0 : 0 ≤ K)
    (hW : K * W + 2 / k.P0 * (3 * (K * W)) ≤ 4 * k.Cch * k.q0) (h : ZspanFamRK F γ cut k cls W K) :
    BudZspanR F γ cut k cls := by
  intro L ω j i t hf τ hτ hne
  obtain ⟨Fs, pos, hpos, h3, hmass⟩ := h L ω j i t hf τ hτ hne
  set S := clsSet (tagF (F := F) (γ := γ) ω τ) (effF (i := i) (t := t) k cls τ) .zspan with hS
  set T := QPBXY.rootT F γ L ω j i
  set n : ℝ := grade F γ ω L j i
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm_le : ∀ f ∈ Fs, (QUY1Tree.msub T f : ℝ) ≤ QUY1Tree.wMass T Fs := by
    intro f hf
    unfold QUY1Tree.wMass
    exact_mod_cast Finset.single_le_sum (f := fun p => QUY1Tree.msub T p) (fun _ _ => Nat.zero_le _) hf
  have hsum : ∑ x ∈ S, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) ≤ 3 * (K * (W * n)) := by
    have e : ∑ x ∈ S, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) =
        ∑ f ∈ Fs, ∑ x ∈ S.filter fun x => pos x = f, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to (fun x hx => (hpos x hx).1) _).symm
    rw [e]
    calc ∑ f ∈ Fs, ∑ x ∈ S.filter fun x => pos x = f, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ)
        ≤ ∑ f ∈ Fs, 3 * (K * (QUY1Tree.msub T f : ℝ)) := by
          refine Finset.sum_le_sum fun f hf => ?_
          calc ∑ x ∈ S.filter fun x => pos x = f, (gr (tagF (F := F) (γ := γ) ω τ) x : ℝ)
              ≤ ∑ x ∈ S.filter fun x => pos x = f, (K * (QUY1Tree.msub T f : ℝ)) := by
                refine Finset.sum_le_sum fun x hx => ?_
                obtain ⟨hxS, hxf⟩ := Finset.mem_filter.mp hx
                have := (hpos x hxS).2
                rw [hxf] at this
                exact this
            _ = ((S.filter fun x => pos x = f).card : ℝ) * (K * QUY1Tree.msub T f) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 3 * (K * (QUY1Tree.msub T f : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast h3 f hf)
                  (mul_nonneg hK0 (Nat.cast_nonneg _))
      _ = 3 * (K * (QUY1Tree.wMass T Fs : ℝ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; unfold QUY1Tree.wMass; push_cast; rfl
      _ ≤ 3 * (K * (W * n)) := by nlinarith
  refine ⟨plyFree k.P0 hP (K * W * n) _ _ (mul_nonneg (mul_nonneg hK0 hW0) hn)
    (fun x hx => effC_pos k _ _ _ (Finset.mem_filter.mp hx).2) (fun x hx => ?_) ?_⟩
  · have h1 := (hpos x hx).2
    have h2 := hm_le _ (hpos x hx).1
    nlinarith
  · have hP' : (0 : ℝ) ≤ 2 / k.P0 := by positivity
    have := mul_le_mul_of_nonneg_left hsum hP'
    nlinarith [mul_le_mul_of_nonneg_right hW hn]

end FamK

/-- **The row at `kTg`, `K = 4`, `W = 3/20`**. -/
theorem kTg_zspan_rowK (Crec : QRPC.ConstRec) :
    (4 : ℝ) * (3 / 20) + 2 / ((QPBXY.kTg Crec).P0 : ℝ) * (3 * (4 * (3 / 20))) ≤
      4 * (QPBXY.kTg Crec).Cch * (QPBXY.kTg Crec).q0 := by
  norm_num [QPBXY.kTg, QPBXY.kT]

/-! ## 2. Tree side: every crowd leaf has mass at least the shell floor of its clock -/

section TreeSide
open QUBxTree

/-- Every crowd leaf `(ms, c)` of `t` has `A c ≤ ms`. -/
def W7kCM (A : ℕ → ℕ) : AT → Prop
  | .leaf k ms c _ => k = .crowd → A c ≤ ms
  | .word _ _ _ _ s g => W7kCM A s ∧ W7kCM A g
  | .gnil => True
  | .gcons _ _ _ p cs r => W7kCM A p ∧ W7kCM A cs ∧ W7kCM A r
  | .cnil => True
  | .ccons y r => W7kCM A y ∧ W7kCM A r
  | .split _ y => W7kCM A y

variable {L : ℕ}

structure W7kCMT (A : ℕ → ℕ) {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, W7kCM A (T.ord i)
  pend : ∀ q, W7kCM A (T.pend q)
  atom : ∀ a, W7kCM A (T.atom a)

theorem w7k_cm_child {A : ℕ → ℕ} {t c : AT} {i : ℕ} (h : W7kCM A t) (hc : QUY1Tree.child t i = some c) :
    W7kCM A c := by
  cases t with
  | leaf => simp [QUY1Tree.child] at hc
  | word _ _ _ _ s g =>
    rcases i with _ | _ | i <;> simp [QUY1Tree.child] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | gnil => simp [QUY1Tree.child] at hc
  | gcons _ _ _ p cs r =>
    rcases i with _ | _ | _ | i <;> simp [QUY1Tree.child] at hc <;> subst hc
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | cnil => simp [QUY1Tree.child] at hc
  | ccons y r =>
    rcases i with _ | _ | i <;> simp [QUY1Tree.child] at hc <;> subst hc
    · exact h.1
    · exact h.2
  | split _ y =>
    rcases i with _ | i <;> simp [QUY1Tree.child] at hc
    subst hc; exact h

theorem w7k_cm_sub {A : ℕ → ℕ} : ∀ (r : List ℕ) (t z : AT), W7kCM A t → QUY1Tree.sub t r = some z →
    W7kCM A z
  | [], t, z, h, hz => by simp [QUY1Tree.sub] at hz; subst hz; exact h
  | i :: r, t, z, h, hz => by
    rw [QUY1Tree.sub_cons] at hz
    cases hc : QUY1Tree.child t i with
    | none => rw [hc] at hz; cases hz
    | some c =>
      rw [hc] at hz
      exact w7k_cm_sub r c z (w7k_cm_child h hc) hz

/-- **A crowd leaf of a tree**: `A c ≤ ms`. -/
theorem w7k_cm_leaf {A : ℕ → ℕ} {t : AT} {p : List ℕ} {ms c : ℕ} {iv : Finset ℕ}
    (h : W7kCM A t) (hp : QUY1Tree.sub t p = some (.leaf .crowd ms c iv)) : A c ≤ ms :=
  (w7k_cm_sub p t _ h hp) rfl

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y)

theorem w7k_cm_prin (hc : W7kCMT P.ashell T) (i : Y.st.ord.idx) :
    W7kCM P.ashell (prinT P T i) := by
  unfold prinT
  split_ifs with hcr
  · intro _; exact Weak.ashell_le_reset P Y.st hcr
  · exact hc.ord i

theorem w7k_cm_cChain {A : ℕ → ℕ} : ∀ l : List AT, (∀ y ∈ l, W7kCM A y) → W7kCM A (cChain l)
  | [], _ => trivial
  | y :: l, h => ⟨h y (by simp), w7k_cm_cChain l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem w7k_cm_gChain {A : ℕ → ℕ} : ∀ l : List Gen, (∀ g ∈ l, W7kCM A g.pr ∧ W7kCM A g.cs) →
    W7kCM A (gChain l)
  | [], _ => trivial
  | g :: l, h => ⟨(h g (by simp)).1, (h g (by simp)).2,
      w7k_cm_gChain l fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem w7k_cm_gens (hc : W7kCMT P.ashell T) {m : ℕ} (w : Fin m → Weak.AccIx P Y.st) :
    W7kCM P.ashell (gensOf P T w) := by
  apply w7k_cm_gChain
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  refine ⟨w7k_cm_prin P T hc a.1.1, w7k_cm_cChain _ fun y hy => ?_⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
  exact hc.atom b

theorem w7k_cm_seed (hc : W7kCMT P.ashell T) (s : Weak.Seed P Y.st) : W7kCM P.ashell (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact hc.ord i
  · exact hc.ord i
  · exact hc.ord i
  · intro h; cases h
  · exact hc.ord i

theorem w7k_cm_word (hc : W7kCMT P.ashell T) (w : Weak.Word P Y.st) : W7kCM P.ashell (wordT P T w) :=
  ⟨w7k_cm_seed P T hc w.2.1.1, w7k_cm_gens P T hc w.2.1.2⟩

theorem w7k_cmt_pass (hc : W7kCMT P.ashell T) : W7kCMT P.ashell (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact hc.ord i.1
    · exact w7k_cm_word P T hc w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact hc.pend q
    · intro h; cases h
    · exact w7k_cm_word P T hc w.1
    · exact ⟨hc.pend w.seed, w7k_cm_gens P T hc w.shells⟩
    · exact ⟨(fun h => by cases h), w7k_cm_gens P T hc z.shells⟩
  atom := by
    rintro (a | i)
    · exact hc.atom a
    · exact hc.ord i.1

end Pass

theorem w7k_cmt_step {A : ℕ → ℕ} {Z : GState L} (g : GData Z) (T : Trees Z) (hc : W7kCMT A T) :
    W7kCMT A (stepTrees g T) where
  ord := by
    rintro (i | q)
    · exact hc.ord i
    · exact hc.pend q.1
  pend q := hc.pend q.1
  atom := by
    rintro (a | τ)
    · exact hc.atom a.1
    · intro h; cases h

theorem w7k_cmt_start {A : ℕ → ℕ} (Y0 : GState L) : W7kCMT A (startTrees Y0) where
  ord _ := show LK.start = LK.crowd → _ from fun h => by cases h
  pend _ := show LK.start = LK.crowd → _ from fun h => by cases h
  atom _ := show LK.start = LK.crowd → _ from fun h => by cases h

theorem w7k_cmt_run (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
    (R0 : PP.Reg) : ∀ j : ℕ, W7kCMT P.ashell (runTreesW P par D gate Y0 R0 j)
  | 0 => w7k_cmt_start Y0
  | j + 1 => w7k_cmt_step _ _ (w7k_cmt_pass P _ (w7k_cmt_run P par D gate Y0 R0 j))

/-- **Crowd leaves of the root tree**: `ashell c ≤ ms`. -/
theorem w7k_rootT_crowd (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) {p : List ℕ} {ms c : ℕ} {iv : Finset ℕ}
    (hp : QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p = some (.leaf .crowd ms c iv)) :
    (F.Pr γ ω).ashell c ≤ ms :=
  w7k_cm_leaf ((w7k_cmt_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L) _ _ j).ord i) hp

end TreeSide

/-! ## 3. Expression side: the stamp of a colleague shell has clock `σ.clock + 1` -/

section ExprSide
open QUBxTree QRL6V2CLink QPBXTCLink

variable {L : ℕ}

mutual
/-- `CSG` with the clock relation `m.k = σ.clock + 1` of the principal stamp. -/
inductive W7kCS : CEx L → Prop
  | tex {e : TEx L} : W7kCS (.tex e)
  | leaf {k : LeafKind} {X : Op L} : W7kCS (.leaf k X)
  | res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} : W7kCS (.res lg e n sh D)
  | pinch {e : CEx L} : W7kCS e → W7kCS (.pinch e)
  | offd {e : CEx L} : W7kCS e → W7kCS (.offd e)
  | conj {T : Op L} {e : CEx L} : W7kCS e → W7kCS (.conj T e)
  | note {m : Note L} {e : CEx L} : W7kCS e → W7kCS (.note m e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} :
      W7kCS s → (∀ k, W7kCSh (sh k)) → W7kCS (.word c s n sh)
inductive W7kCSh : CEx L → Prop
  | shell {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {m : Note L} {b : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} :
      m.grade = σ.grade → m.k = σ.clock + 1 → W7kCS b → (∀ k, W7kCS (cs k)) →
        W7kCSh (.shell σ c κ0 (.offd (.note m b)) n nums cs)
end

structure W7kInv {Y : GState L} (e : CExP Y) : Prop where
  ord : ∀ i, W7kCS (e.ord i)
  pend : ∀ q, W7kCS (e.pend q)
  atom : ∀ a, W7kCS (e.atom a)

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : CExP Y}

theorem w7k_cshExC (h : W7kInv e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (hk : Y.st.k = j + 1) (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    W7kCSh (cshExC P j e c i t) := by
  obtain ⟨b, hb⟩ := hon i
  have hi := h.ord i
  unfold cshExC
  rw [hb] at hi ⊢
  cases hi with
  | note hb' => exact W7kCSh.shell rfl (by show Y.st.k = j + 1; exact hk) hb' fun _ => h.atom _

theorem w7k_cseedEx (h : W7kInv e) (s : Weak.Seed P Y.st) : W7kCS (cseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact W7kCS.pinch (h.ord i)
  · exact W7kCS.offd (h.ord i)
  · unfold cseedEx cresEx; exact W7kCS.res
  · exact h.ord i

theorem w7k_cwordEx (h : W7kInv e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (hk : Y.st.k = j + 1) (w : Weak.Word P Y.st) : W7kCS (cwordEx P j e w) :=
  W7kCS.word (w7k_cseedEx P j h _) fun _ => w7k_cshExC P j h hon hk _ _ _

theorem w7k_inv_pass (h : W7kInv e) (hon : ∀ i, ∃ b, e.ord i = .note (ordNote Y i) b)
    (hk : Y.st.k = j + 1) : W7kInv (e.pass P j) where
  ord := fun x => by
    show W7kCS (CEx.note _ (cexPassOrd P j e x))
    refine W7kCS.note ?_
    rcases x with i | w
    · exact h.ord i.1
    · exact w7k_cwordEx P j h hon hk _
  pend := fun x => by
    show W7kCS (CEx.note _ (cexPassPend P j e x))
    refine W7kCS.note ?_
    rcases x with ((q | i | w | w) | z)
    · exact h.pend q
    · unfold cexPassPend cresEx; exact W7kCS.res
    · exact w7k_cwordEx P j h hon hk _
    · exact W7kCS.word (h.pend _) fun _ => w7k_cshExC P j h hon hk _ _ _
    · exact W7kCS.word (by unfold cresEx; exact W7kCS.res) fun _ => w7k_cshExC P j h hon hk _ _ _
  atom := fun x => by
    show W7kCS (CEx.note _ (cexPassAtom P e x))
    refine W7kCS.note ?_
    rcases x with a | i
    · exact h.atom a
    · exact W7kCS.pinch (h.ord i.1)

end Pass

theorem w7k_inv_step {Z : GState L} {e : CExP Z} (g : GData Z) (h : W7kInv e) : W7kInv (e.step g) where
  ord := fun x => by
    show W7kCS (CEx.note _ (cexStepOrd e g x))
    refine W7kCS.note ?_
    rcases x with i | q
    · exact W7kCS.conj (h.ord i)
    · exact W7kCS.conj (h.pend q.1)
  pend := fun q => W7kCS.note (W7kCS.conj (h.pend q.1))
  atom := fun x => by
    show W7kCS (CEx.note _ (cexStepAtom e g x))
    refine W7kCS.note ?_
    rcases x with a | τ
    · exact h.atom a.1
    · exact W7kCS.leaf

theorem w7k_inv_start (Y : GState L) : W7kInv (CExP.start Y) :=
  ⟨fun _ => W7kCS.note W7kCS.leaf, fun _ => W7kCS.note W7kCS.leaf, fun _ => W7kCS.note W7kCS.leaf⟩

theorem w7k_inv_texCW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg)
    (hk : ∀ j, (runStW P par D gate Y0 R0 j).1.st.k = j + 1) :
    ∀ j : ℕ, W7kInv (texCW P par D gate Y0 R0 j)
  | 0 => w7k_inv_start Y0
  | j + 1 => w7k_inv_step _ (w7k_inv_pass P j (w7k_inv_texCW P par D gate Y0 R0 hk j)
      (onote_run P par D gate Y0 R0 j) (hk j))

theorem w7k_cs_rootE (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) :
    W7kCS (QPBXTCLink.rootE F γ L ω j i) :=
  (w7k_inv_texCW _ _ _ _ _ _ (fun j => QPKeys.clock F γ ω L j) j).ord i

/-! ### Navigation with the clock relation -/

/-- The principal link with the clock relation. -/
def W7kPL (pr : AT) (σ : SInfo L) : Prop :=
  ∃ m : Note L, m.grade = σ.grade ∧ m.k = σ.clock + 1 ∧
    ((∃ y b, pr = .split false y ∧ TM y (.note m b)) ∨
      ∃ ms, pr = .leaf .crowd ms m.k (QPBXY.natSites m.sites) ∧ m.ext = m.sites)

def W7kConcl (t : AT) (q : List ℕ) (σ : SInfo L) : Prop :=
  (∃ d iv x pr csT r, QUY1Tree.sub t q = some (.gcons d iv x pr csT r) ∧ W7kPL pr σ) ∨
    ∃ p', p' <+: q ∧ p'.length < q.length ∧ ∃ k ms c iv, QUY1Tree.sub t p' = some (.leaf k ms c iv)

theorem w7k_concl_leaf {t : AT} {p q : List ℕ} {σ : SInfo L} {k : LK} {ms c : ℕ} {iv : Finset ℕ}
    (hp : QUY1Tree.sub t p = some (.leaf k ms c iv)) (hq : p ++ [0] <+: q) : W7kConcl t q σ := by
  refine Or.inr ⟨p, (List.prefix_append _ _).trans hq, ?_, k, ms, c, iv, hp⟩
  have := hq.length_le
  simp at this
  omega

theorem w7k_nav {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShO e p q σ) :
    ∀ (y t : AT), TM y e → W7kCS e → QUY1Tree.sub t p = some y → W7kConcl t q σ :=
  @ShO.rec L
    (fun e p q σ _ => ∀ (y t : AT), TM y e → W7kCS e → QUY1Tree.sub t p = some y → W7kConcl t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TMG y l → (∀ s ∈ l, W7kCSh s) → QUY1Tree.sub t p = some y →
      W7kConcl t q σ)
    (fun l p q σ _ => ∀ (y t : AT), TMC y l → (∀ s ∈ l, W7kCS s) → QUY1Tree.sub t p = some y →
      W7kConcl t q σ)
    -- note
    (fun _ ih y t hT hC hs => by
      cases hT with
      | note _ hT' _ _ => cases hC with | note hC' => exact ih y t hT' hC' hs)
    -- conj
    (fun _ ih y t hT hC hs => by
      cases hT with
      | conj hT' => cases hC with | conj hC' => exact ih y t hT' hC' hs)
    -- pinch
    (fun _ ih y t hT hC hs => by
      cases hT with
      | pinch hT' => cases hC with | pinch hC' => exact ih _ t hT' hC' (QRL6V2CLink.sub_snoc hs rfl))
    -- offd
    (fun h' ih y t hT hC hs => by
      cases hT with
      | offd hT' => cases hC with | offd hC' => exact ih _ t hT' hC' (QRL6V2CLink.sub_snoc hs rfl)
      | crowd _ => exact w7k_concl_leaf hs (shO_prefix h'))
    -- seed
    (fun _ ih y t hT hC hs => by
      cases hT with
      | word hs' _ => cases hC with | word hc _ => exact ih _ t hs' hc (QRL6V2CLink.sub_snoc hs rfl))
    -- gens
    (fun _ ih y t hT hC hs => by
      cases hT with
      | word _ hg =>
        cases hC with
        | word _ hc =>
          refine ih _ t hg (fun s hs' => ?_) (QRL6V2CLink.sub_snoc hs rfl)
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs'
          exact hc k)
    -- here
    (fun y t hT hC hs => by
      cases hT with
      | cons hpr _ _ =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell hg hk _ _ =>
          cases hpr with
          | offd hT' => exact Or.inl ⟨_, _, _, _, _, _, hs, _, hg, hk, Or.inl ⟨_, _, rfl, hT'⟩⟩
          | crowd he => exact Or.inl ⟨_, _, _, _, _, _, hs, _, hg, hk, Or.inr ⟨_, rfl, he⟩⟩)
    -- prin
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons hpr _ _ =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell _ _ hb _ => exact ih _ t hpr (W7kCS.offd (W7kCS.note hb)) (QRL6V2CLink.sub_snoc hs rfl))
    -- conns
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons _ hcs _ =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell _ _ _ hk =>
          refine ih _ t hcs (fun s hs' => ?_) (QRL6V2CLink.sub_snoc hs rfl)
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs'
          exact hk k)
    -- rest
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons _ _ hr =>
        exact ih _ t hr (fun s hs' => hC s (List.mem_cons_of_mem _ hs')) (QRL6V2CLink.sub_snoc hs rfl))
    -- head
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons hy _ => exact ih _ t hy (hC _ (List.mem_cons_self ..)) (QRL6V2CLink.sub_snoc hs rfl))
    -- rest
    (fun _ ih y t hT hC hs => by
      cases hT with
      | cons _ hr =>
        exact ih _ t hr (fun s hs' => hC s (List.mem_cons_of_mem _ hs')) (QRL6V2CLink.sub_snoc hs rfl))
    _ _ _ _ h

theorem w7k_shO_rootT {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {L : ℕ} {ω : Disorder}
    (hω : AJGood.UnitBox ω) {j : ℕ} {i : (St F γ ω L j).ord.idx} {q : List ℕ} {σ : SInfo L}
    (hs : ShO (QPBXTCLink.rootE F γ L ω j i) [] q σ) :
    W7kConcl (QPBXY.rootT F γ L ω j i) q σ :=
  w7k_nav hs _ _ ((linv_canon h hω L j).1.ord i) (w7k_cs_rootE F γ L ω j i) rfl

end ExprSide

/-! ## 4. The crowd leaf: grade ≤ 4 · mass -/

/-- **Numerics at `F3g`**: `ashell c = ⌊(39/40) a_c⌋`, so `9 a_c ≤ 10 · ashell c` for `c ≥ 1`. -/
theorem w7k_ashell_num (c : ℕ) (hc : 1 ≤ c) :
    9 * QPConstEx.aT c ≤ 10 * ⌊(39 / 40 : ℝ) * (QPConstEx.aT c : ℝ)⌋₊ := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have h40 := QPConstEx.aT_ge c'
  have hl := Nat.lt_floor_add_one ((39 / 40 : ℝ) * (QPConstEx.aT (c' + 1) : ℝ))
  have h40' : (40 : ℝ) ≤ (QPConstEx.aT (c' + 1) : ℝ) := by exact_mod_cast h40
  have : (9 * QPConstEx.aT (c' + 1) : ℝ) ≤ 10 * (⌊(39 / 40 : ℝ) * (QPConstEx.aT (c' + 1) : ℝ)⌋₊ : ℝ) := by
    linarith
  exact_mod_cast this

/-- **The grade bound**: `n < a_{c+1}`, `ms ≥ ashell c` give `n ≤ 4 ms`. -/
theorem w7k_grade_le (c n ms : ℕ) (hc : 1 ≤ c) (hn : n < QPConstEx.aT (c + 1))
    (hms : ⌊(39 / 40 : ℝ) * (QPConstEx.aT c : ℝ)⌋₊ ≤ ms) : n ≤ 4 * ms := by
  have h1 := w7k_ashell_num c hc
  have h2 := (QPConstEx.aT_ratio_nat c).2
  omega

section Crowd
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (θ : ℝ)

/-- **Entries strictly inside a crowd leaf** do not occur among zero-span entries (hypothesis: the crowded
principal's note is cut by `cutYO`; needs the cut-aware exposure invariant). -/
def W7NoInside : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ (e : List ℕ × SInfo L × KRow) (q : List ℕ), W7Ent F γ θ L ω j i t τ e q →
        ¬ ∃ (p' : List ℕ) (k : QUBxTree.LK) (ms c : ℕ) (iv : Finset ℕ), p' <+: q ∧ p'.length < q.length ∧
          QUY1Tree.sub (QPBXY.rootT F γ L ω j i) p' = some (.leaf k ms c iv)

/-- **The non-split principal with constant `K`**. -/
def W7CrowdStmtK (K : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx),
    CapFail F γ L ω j i t → ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
      ∀ (e : List ℕ × SInfo L × KRow) (q : List ℕ), W7Ent F γ θ L ω j i t τ e q →
        ¬ W7Split (QPBXY.rootT F γ L ω j i) q →
          (∃ y, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) (q ++ [0]) = some y) ∧
            (e.2.1.grade : ℝ) ≤ K * QUY1Tree.msub (QPBXY.rootT F γ L ω j i) (q ++ [0])

end Crowd

section CrowdProof
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- **`W7CrowdStmtK` at `F3g` with `K = 4`**, from the absence of entries strictly inside a crowd leaf.
For a crowd-leaf principal: `ms = reset ≥ ashell c`, `c = m.k = σ.clock + 1`, `σ.grade < a_{c+1}`. -/
theorem w7k_crowdK_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hNo : W7NoInside (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    W7CrowdStmtK (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3) 4 := by
  intro L ω j i t hf τ hτ hne e q hE hns
  have hleg := QXFinal.legal_X P.densityBound hγ
  obtain ⟨he, hr, hz, hq⟩ := hE
  obtain ⟨q'', hq'', hsh⟩ := QRL6G.tagPF_shO hτ he hr
  have h1 : q'' = q := List.append_cancel_left (hq''.symm.trans hq)
  subst h1
  have hc := w7k_shO_rootT hleg hf.1 hsh
  rcases hc with ⟨d, iv, x, pr, csT, r, hq', m, hm, hk, hpl⟩ | ⟨p', hp, hlt, k, ms, c, iv, hp'⟩
  · rcases hpl with ⟨y, b, hpr, -⟩ | ⟨ms, hpr, -⟩
    · exact absurd ⟨d, iv, x, y, csT, r, by rw [hq', hpr]⟩ hns
    · subst hpr
      have hleaf : QUY1Tree.sub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q'' ++ [0]) =
          some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) := QRL6V2CLink.sub_snoc hq' rfl
      refine ⟨⟨_, hleaf⟩, ?_⟩
      have hmsub : QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q'' ++ [0]) = ms := by
        unfold QUY1Tree.msub; rw [hleaf]; rfl
      rw [hmsub]
      have hms := w7k_rootT_crowd (F3g Crec P QUConst.qStar) γ L ω j i hleaf
      -- the tag of the entry
      have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd =
          tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
      have hx : e.2 ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := by
        rw [← hmap]; exact List.mem_map_of_mem he
      have hP : ((F3g Crec P QUConst.qStar).Pr γ ω).Valid :=
        SH.withRq_valid (F3g Crec P QUConst.qStar).bp hleg.valid
      have hC := QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω
      obtain ⟨-, h2, -⟩ := QRL6A.sow_of_tag hleg hf.1 hP hC hτ hx hr
      have hc1 : 1 ≤ m.k := by omega
      have hash : ((F3g Crec P QUConst.qStar).Pr γ ω).ashell m.k =
          ⌊(39 / 40 : ℝ) * (QPConstEx.aT m.k : ℝ)⌋₊ := by
        have hkc : ((F3g Crec P QUConst.qStar).Pr γ ω).kc ≤ (m.k : ℕ∞) := by
          show (1 : ℕ∞) ≤ _
          exact_mod_cast hc1
        unfold Params.ashell
        simp only [hkc, ↓reduceIte]
        rfl
      rw [hash] at hms
      have h2' : e.2.1.grade < QPConstEx.aT (m.k + 1) := by
        have : m.k + 1 = e.2.1.clock + 2 := by omega
        rw [this]; exact h2
      have := w7k_grade_le m.k e.2.1.grade ms hc1 h2' hms
      exact_mod_cast this
  · exact absurd ⟨p', k, ms, c, iv, hp, hlt, hp'⟩ (hNo L ω j i t hf τ hτ hne e q'' ⟨he, hr, hz, hq⟩)

end CrowdProof

/-! ## 5. Assembly with the constant `K` -/

section AssemblyK
variable {F : RuleFam} {γ θ : ℝ} {cut : CutFam F γ} {C θ0 β' : ℝ} {K0 : Count.Consts} {K : ℝ}

/-- The per-entry charge data with constant `K ≥ 1`. -/
theorem w7k_entry (hK : 1 ≤ K) (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K0)
    (hO : W7OwnStop F γ cut θ) (hC : W7CrowdStmtK F γ cut θ K) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0)
    {e : List ℕ × SInfo L × KRow} {q : List ℕ} (hE : W7Ent F γ θ L ω j i t τ e q) :
    QPBXY.StopAt F γ θ L ω j i (q ++ [0]) ∧
      (∃ y, QUY1Tree.sub (QPBXY.rootT F γ L ω j i) (q ++ [0]) = some y) ∧
      (e.2.1.grade : ℝ) ≤ K * QUY1Tree.msub (QPBXY.rootT F γ L ω j i) (q ++ [0]) := by
  refine ⟨hO L ω j i t hf τ hτ hne e q hE, ?_⟩
  by_cases hs : W7Split (QPBXY.rootT F γ L ω j i) q
  · obtain ⟨he, hr, -, hq⟩ := hE
    obtain ⟨q'', hq'', hsh⟩ := QRL6G.tagPF_shO hτ he hr
    have h1 : q'' = q := List.append_cancel_left (hq''.symm.trans hq)
    subst h1
    have hc := QRL6V2CLink.shO_rootT h hf.1 hsh
    obtain ⟨hv, hm⟩ := w7g_split_of_concl hc hs
    refine ⟨hv, ?_⟩
    rw [hm]
    have : (0 : ℝ) ≤ e.2.1.grade := Nat.cast_nonneg _
    nlinarith
  · exact hC L ω j i t hf τ hτ hne e q hE hs

end AssemblyK

section MainK
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- **`ZspanFamRK` at the actual classification** (`W = 3/20`, `K = 4`). Leaves: `W7OwnStop` (position is a
stop), `W7CrowdStmtK` (proved by `w7k_crowdK_F3g` from `W7NoInside`), `W7AntiStmt`. -/
theorem zspanFamRK_F3g {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hO : W7OwnStop (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3))
    (hC : W7CrowdStmtK (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (2 / 3) 4)
    (hA : W7AntiStmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    ZspanFamRK (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) (3 / 20) 4 := by
  intro L ω j i t hf τ hτ hne
  have hleg := QXFinal.legal_X P.densityBound hγ
  set tl := tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ with htl
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd = tl :=
    QRL6F.pfTagP_map_snd _ _ τ []
  have hlen : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length = tl.length := by
    rw [← hmap]; simp
  have hw := (QRL6D.chainClockR (F3g Crec P QUConst.qStar) γ
    (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) L ω j i t hf τ hτ hne).1
  have hget : ∀ x : Fin tl.length, ∃ e, (tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]? = some e ∧
      e.2 = tl.get x := by
    intro x
    have h1 : tl[x.val]? = some (tl.get x) := by simp
    have h2 : tl[x.val]? = ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd)[x.val]? := by
      rw [hmap]
    rw [h2, List.getElem?_map] at h1
    obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp h1
    exact ⟨e, he, he2⟩
  set pos : Fin tl.length → List ℕ := fun x =>
    (((tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]?).map fun e => e.1.drop 2 ++ [0]).getD [] with hpos
  set S := clsSet tl (effF (i := i) (t := t) (QPBXY.kTg Crec)
    (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) τ) .zspan with hS
  have key : ∀ x ∈ S, ∃ (e : List ℕ × SInfo L × KRow) (q : List ℕ),
      (tagPF (F3g Crec P QUConst.qStar) γ ω τ)[x.val]? = some e ∧ pos x = q ++ [0] ∧
      W7Ent (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i t τ e q ∧
      QPBXY.StopAt (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i (q ++ [0]) ∧
      (∃ y, QUY1Tree.sub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) = some y) ∧
      (gr tl x : ℝ) ≤ 4 * QUY1Tree.msub (QPBXY.rootT (F3g Crec P QUConst.qStar) γ L ω j i) (q ++ [0]) := by
    intro x hx
    obtain ⟨e, he, he2⟩ := hget x
    have hx' : effF (i := i) (t := t) (QPBXY.kTg Crec)
        (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) τ
        (tl.get x).1 = some .zspan := (Finset.mem_filter.mp hx).2
    obtain ⟨hr, hz⟩ := w7g_eff_zspan hx'
    have hemem : e ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ := List.mem_of_getElem? he
    have e21 : e.2.1 = (tl.get x).1 := by rw [he2]
    rw [← e21] at hr hz
    obtain ⟨q, hq, -⟩ := QRL6G.tagPF_shO hτ hemem hr
    have hE : W7Ent (F3g Crec P QUConst.qStar) γ (2 / 3) L ω j i t τ e q := ⟨hemem, hr, hz, hq⟩
    obtain ⟨h1, h2, h3⟩ := w7k_entry (by norm_num) hleg hO hC hf hτ hne hE
    refine ⟨e, q, he, ?_, hE, h1, h2, ?_⟩
    · simp only [hpos, he, Option.map_some, Option.getD_some, hq]
      simp
    · unfold gr
      rw [← e21]; exact h3
  refine ⟨S.image pos, pos, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, q, -, hp, -, -, -, h3⟩ := key x hx
    exact ⟨Finset.mem_image_of_mem _ hx, by rw [hp]; exact h3⟩
  · intro f hf'
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨e0, q0, he0, hp0, hE0, -⟩ := key x0 hx0
    have hcnt := QRL6F.pfTagP_cnt _ _ τ [] hw ([0, 0] ++ q0)
    have hfin := QRL6F.pfCard_fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ)
      (fun a => a.1 = [0, 0] ++ q0)
    have hlt : ∀ x : Fin tl.length, x.val < (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length :=
      fun x => by rw [hlen]; exact x.2
    have hmem : ∀ x ∈ S.filter (fun x => pos x = pos x0),
        ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).get (⟨x.val, hlt x⟩ :
          Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length)).1 = [0, 0] ++ q0 := by
      intro x hx
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨e, q, he, hp, hE, -⟩ := key x hxS
      rw [hp, hp0] at hxp
      have hq : q = q0 := List.append_cancel_right hxp
      subst hq
      have : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).get ⟨x.val, hlt x⟩ = e := by
        simpa [List.getElem?_eq_getElem (hlt x)] using he
      rw [this]; exact hE.2.2.2
    calc (S.filter fun x => pos x = pos x0).card
        ≤ (Finset.univ.filter fun v : Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length =>
            ((tagPF (F3g Crec P QUConst.qStar) γ ω τ).get v).1 = [0, 0] ++ q0).card :=
          Finset.card_le_card_of_injOn (fun x => (⟨x.val, hlt x⟩ :
            Fin (tagPF (F3g Crec P QUConst.qStar) γ ω τ).length))
            (fun x hx => by
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
              exact hmem x hx)
            (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      _ ≤ 3 := by
        have h2 : List.countP (fun a : List ℕ × SInfo L × KRow =>
            @decide (a.1 = [0, 0] ++ q0) (Classical.propDecidable _))
            (tagPF (F3g Crec P QUConst.qStar) γ ω τ) ≤ 3 := by convert hcnt
        convert hfin.le.trans h2
  · refine le_trans (QUTreeF3.wMass_F3g (Crec := Crec) P QUConst.qStar hγ hf
      (Fs := S.image pos) ⟨?_, ?_, ?_⟩) le_rfl
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e, q, -, hp', -, -, h2, -⟩ := key x hx
      rw [hp']; exact h2
    · intro p hp p' hp' hne' hpre
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨e, q, -, hp1, hE, -⟩ := key x hx
      obtain ⟨e', q', -, hp2, hE', -⟩ := key x' hx'
      rw [hp1, hp2] at hne' hpre
      exact hA L ω j i t hf τ hτ hne e e' q q' hE hE' (fun h => hne' (by rw [h])) hpre
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨e, q, -, hp', -, h1, -⟩ := key x hx
      rw [hp']; exact h1

/-- **`BudZspanR` at `F3g`** with `K = 4` (leaves `W7OwnStop`, `W7NoInside`, `W7AntiStmt`). -/
theorem budZspanR_F3gK {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hO : W7OwnStop (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3))
    (hNo : W7NoInside (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3))
    (hA : W7AntiStmt (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    BudZspanR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) :=
  budZspanR_of_famK (by norm_num [QPBXY.kTg, QPBXY.kT]) (by norm_num) (by norm_num)
    (kTg_zspan_rowK Crec)
    (zspanFamRK_F3g P hγ KA p' ps hO (w7k_crowdK_F3g P hγ hNo) hA)

end MainK

end QRM7
