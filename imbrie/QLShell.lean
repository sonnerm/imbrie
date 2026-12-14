import imbrie.I1QNat
import imbrie.I1RLDefs
import imbrie.I1RPShell
import imbrie.I1RPVal
import imbrie.QLWin

/-! # QLShell · change of partition for the PV shells: `A_t` and `Â_t` are local (Lemma RL (iv), stage 1)

Round QA, wave 2, prover FL. Log `QL_FL_log.md` §1.

**Source.** `formal_run.md` §7.2 Lemma RL clause (iv) (l.865–871); (X1) row "inverse and shells". The obstacle
named in `I1RP_log.md` §P-4 (a): the shell `A_t = antisym (pull (PV shell of lift g^off))` (`PX.Weak.A`) is built in
the cell coordinates of the partition (`Transfer.lift`, `Transfer.pull`, the frame `State.pvFrame`).

**What the construction reads, in sites.** The PV shell of an index `t` is the entrywise product of `lift g^off`
with a real kernel `ker F f t` (`pv_eq_ker`), and `pull (ofScalar s (lift W)) u v = s (enc u) (enc v) · W u v`
(`Transfer.pull_ofScalar_lift`). The kernel is a function of the numbers `Δ_j l r` (connectors `j`) and
`gap l r = Σ_j Δ_j l r` (all atoms `j`) at the windows `(l, r)` up to `(dl t, dr t)`, and

    Δ_j l r (enc u) (enc v) = sv j W u − sv j W v,     W = the window `(l, r)` as a set of sites,
    sv j W u = Re d_j(z, z),  z = u on W ∩ I(Σ_j), the plus label on I(Σ_j) \ W, 0 off I(Σ_j)      (`Δ_site`).

At an entry with `g^off u v ≠ 0`, `u` and `v` agree off `I(Σ_g)` (`goff_agree`, support of the record), and then
only the atoms whose booking meets `I(Σ_g)` contribute to `gap` (`gap_sub`).

**Statement (`A_eq`, `Ahat_eq`).** Two states with the same names inside `K` (`LocIso K`), equal values inside `K`
(`ValAgree`), a principal `g` inside `K` supported on its booking, **every atom (of any kind) whose booking meets
`I(Σ_g)` inside `K` in both states** (`AllClos`), the same window (`Weak.win`: the factor `rq` and `δ_{p_g}`) and
cutoff: for every admissible shell index over atoms inside `K`,

    A_t′ = A_t   and   Â_t′ = Â_t     as operators on the chain (`Op L`),

whatever the two partitions are outside `K`. The hypotheses that are new with respect to the metadata half
(`I1RPPass.passIso_near`): `AllClos` (all atoms, not only positive ones: bare atoms and tables meeting the
principal enter `gap`), the support of the record, and `SameVal` (`χ`, `ε`, `κ`, `B`) with the factor `rq`.
Where they hold: `QL_FL_log.md` §1. -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace QLShell

open MBL PX PX.PW I1RLDefs I1QNat I1RPShell I1RPVal QLWin

variable {L : ℕ}

/-! ## The kernel of a shell -/

section Ker
variable {n : ℕ} {σ ι : Type} [Fintype ι]

/-- The scalar kernel of the PV shell of an index. -/
def ker (F : PV.Frame n σ ι) (f : ℝ → ℝ) : ShellIx ι → PV.Cfg n σ → PV.Cfg n σ → ℝ
  | .base => fun u v => f (F.gap 0 0 u v)
  | .oneL l j => fun u v =>
      F.eI j l 0 u v * ImbrieModel.RecordStage.first f (F.gap (l+1) 0 u v) (F.gap l 0 u v)
  | .oneR r j => fun u v =>
      F.bI j 0 r u v * ImbrieModel.RecordStage.first f (F.gap 0 (r+1) u v) (F.gap 0 r u v)
  | .mixD l r j => fun u v =>
      F.dI j l r u v * ImbrieModel.RecordStage.first f (F.gap (l+1) (r+1) u v) (F.gap (l+1) r u v)
  | .mixBC l r j k => fun u v => F.bI j l r u v * F.cI k l r u v *
      ImbrieModel.RecordStage.second f (F.gap (l+1) (r+1) u v) (F.gap l r u v) (F.gap l (r+1) u v)
  | .mixBE l r j k => fun u v => F.bI j l r u v * F.eI k l r u v *
      ImbrieModel.RecordStage.second f (F.gap (l+1) r u v) (F.gap (l+1) (r+1) u v) (F.gap l r u v)

/-- **Every PV shell is the entrywise product of the principal with its kernel.** -/
theorem pv_eq_ker (F : PV.Frame n σ ι) (f : ℝ → ℝ) (W : PV.Mat n σ) (t : ShellIx ι) :
    t.pv F f W = PV.ofScalar (ker F f t) W := by
  cases t <;> rfl

end Ker

/-- **The kernel reads `Δ` and `gap` at the windows up to `(dl t, dr t)` only.** -/
theorem ker_congr {n n' : ℕ} {σ σ' ι ι' κ : Type} [Fintype ι] [Fintype ι'] (F : PV.Frame n σ ι)
    (F' : PV.Frame n' σ' ι') (f : ℝ → ℝ) (φ : κ → ι) (φ' : κ → ι') (t : ShellIx κ) (x y : PV.Cfg n σ)
    (x' y' : PV.Cfg n' σ')
    (hd : ∀ l r, l ≤ dl t → r ≤ dr t → F'.gap l r x' y' = F.gap l r x y ∧
      ∀ j, F'.Δ (φ' j) l r x' y' = F.Δ (φ j) l r x y) :
    ker F' f (smap φ' t) x' y' = ker F f (smap φ t) x y := by
  cases t with
  | base =>
    obtain ⟨g0, -⟩ := hd 0 0 le_rfl le_rfl
    simp only [smap, ker, g0]
  | oneL l j =>
    obtain ⟨g1, d1⟩ := hd (l+1) 0 le_rfl le_rfl
    obtain ⟨g0, d0⟩ := hd l 0 (Nat.le_succ l) le_rfl
    simp only [smap, ker, PV.Frame.eI, g1, g0, d1, d0]
  | oneR r j =>
    obtain ⟨g1, d1⟩ := hd 0 (r+1) le_rfl le_rfl
    obtain ⟨g0, d0⟩ := hd 0 r le_rfl (Nat.le_succ r)
    simp only [smap, ker, PV.Frame.bI, g1, g0, d1, d0]
  | mixD l r j =>
    obtain ⟨g11, d11⟩ := hd (l+1) (r+1) le_rfl le_rfl
    obtain ⟨g10, d10⟩ := hd (l+1) r le_rfl (Nat.le_succ r)
    obtain ⟨-, d01⟩ := hd l (r+1) (Nat.le_succ l) le_rfl
    obtain ⟨-, d00⟩ := hd l r (Nat.le_succ l) (Nat.le_succ r)
    simp only [smap, ker, PV.Frame.dI, g11, g10, d11, d10, d01, d00]
  | mixBC l r j k =>
    obtain ⟨g11, d11⟩ := hd (l+1) (r+1) le_rfl le_rfl
    obtain ⟨g01, d01⟩ := hd l (r+1) (Nat.le_succ l) le_rfl
    obtain ⟨g00, d00⟩ := hd l r (Nat.le_succ l) (Nat.le_succ r)
    simp only [smap, ker, PV.Frame.bI, PV.Frame.cI, PV.Frame.eI, g11, g01, g00, d11, d01, d00]
  | mixBE l r j k =>
    obtain ⟨g11, -⟩ := hd (l+1) (r+1) le_rfl le_rfl
    obtain ⟨g10, d10⟩ := hd (l+1) r le_rfl (Nat.le_succ r)
    obtain ⟨-, d01⟩ := hd l (r+1) (Nat.le_succ l) le_rfl
    obtain ⟨g00, d00⟩ := hd l r (Nat.le_succ l) (Nat.le_succ r)
    simp only [smap, ker, PV.Frame.bI, PV.Frame.eI, g11, g10, g00, d10, d01, d00]

/-! ## The frame of a principal in sites -/

section Site
variable (X : State L)

/-- The configuration at which the atom `j` is read in the context with window `W` (sites): `u` on
`W ∩ I(Σ_j)`, the plus label on `I(Σ_j) \ W`, `0` off `I(Σ_j)`. -/
def zc (j : X.aIdx) (W : Finset (Fin L)) (u : Config L) : Config L :=
  MBL.splice (X.part.phys (X.atom j).book) (MBL.splice W u X.plus) 0

/-- The value of the atom `j` in the context with window `W` (sites). -/
def sv (j : X.aIdx) (W : Finset (Fin L)) (u : Config L) : ℝ :=
  ((X.atom j).op (zc X j W u) (zc X j W u)).re

/-- **`Δ_j l r` in sites.** -/
theorem Δ_site (B : Finset (Fin X.part.n)) (j : X.aIdx) (l r : ℕ) (u v : Config L) :
    (X.pvFrame B).Δ j l r (Transfer.enc X.part u) (Transfer.enc X.part v) =
      sv X j (winS X.part B l r) u - sv X j (winS X.part B l r) v := by
  have key : ∀ x : Config L, Transfer.dec X.part (PV.splice (X.atom j).book
      ((X.pvFrame B).ev ((X.pvFrame B).win l r) (Transfer.enc X.part x)) fun _ => 0) =
      zc X j (winS X.part B l r) x := by
    intro x
    rw [Transfer.dec_splice]
    unfold PV.Frame.ev
    rw [Transfer.dec_splice, Transfer.dec_enc]
    rfl
  show ((X.atom j).op (Transfer.dec X.part _) (Transfer.dec X.part _)).re -
    ((X.atom j).op (Transfer.dec X.part _) (Transfer.dec X.part _)).re = _
  rw [key u, key v]
  rfl

/-- At a pair agreeing off `I(B)`, only the atoms inside `K` contribute to `gap`, if every atom whose booking
meets `I(B)` lies in `K`. -/
theorem gap_sub {B : Finset (Fin X.part.n)} (hB : X.part.IsBooking B) {u v : Config L}
    (huv : ∀ i ∉ X.part.phys B, u i = v i) (p : X.aIdx → Prop)
    (hcl : ∀ j, (X.part.phys (X.atom j).book ∩ X.part.phys B).Nonempty → p j) (l r : ℕ) :
    (X.pvFrame B).gap l r (Transfer.enc X.part u) (Transfer.enc X.part v) =
      ∑ j : {j // p j}, (X.pvFrame B).Δ j.1 l r (Transfer.enc X.part u) (Transfer.enc X.part v) := by
  unfold PV.Frame.gap
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ (Finset.univ.filter p)) ?_).symm
    (Finset.sum_subtype _ (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _)
  intro j _ hj
  have hnp : ¬ p j := fun hp => hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hp⟩)
  have hag : PV.AgreeOff (X.pvFrame B).P (Transfer.enc X.part u) (Transfer.enc X.part v) := by
    rw [State.pvFrame_P X hB]
    exact Transfer.agreeOff_enc X.part huv
  apply (X.pvFrame B).Δ_zero_of_disjoint hag
  intro i hi hiP
  rw [State.pvFrame_P X hB] at hiP
  exact hnp (hcl j ((I1RPCell.inter_nonempty_iff X.part _ _).1 ⟨i, Finset.mem_inter.2 ⟨hi, hiP⟩⟩))

/-- A nonzero entry of `g^off` joins two configurations that agree off the booking, for a record supported on
its booking. -/
theorem goff_agree {i : X.ord.idx}
    (hsup : MFI.SupportedOn (X.part.phys (X.ord.entry i).book) (X.ord.entry i).op) {x y : Config L}
    (h : Weak.goff X i x y ≠ 0) : ∀ s ∉ X.part.phys (X.ord.entry i).book, x s = y s := by
  by_contra hne
  apply h
  have hxy : x ≠ y := fun he => hne (fun s _ => by rw [he])
  have h0 := (ImbrieModel.CrowdedRun.entries_of_support hsup).zero x y hne
  simp only [Weak.goff, Weak.gd, pinch, Matrix.sub_apply, h0, Matrix.diagonal_apply_ne _ hxy, sub_self]

end Site

/-! ## Two states with the same names and values inside `K` -/

/-- **The reach of the values of one principal**: every atom (of any kind) whose booking meets `S` lies in `K`. -/
def AllClos (S K : Finset (Fin L)) (Y : GState L) : Prop :=
  ∀ j, (Y.st.part.phys (Y.st.atom j).book ∩ S).Nonempty → aSupp Y j ⊆ K

/-- **The parameters agree on the numbers the values read** (besides `SameMeta` and the factor `rq`). -/
structure SameVal (P P' : Params) : Prop where
  χ : P'.χ = P.χ
  ε : P'.ε = P.ε
  κ : P'.κ = P.κ
  B : P'.B = P.B

theorem SameVal.refl (P : Params) : SameVal P P := ⟨rfl, rfl, rfl, rfl⟩

theorem SameVal.δ {P P' : Params} (h : SameVal P P') (p : ℕ) : P'.δ p = P.δ p := by
  unfold Params.δ; rw [h.ε, h.κ]

theorem SameVal.M {P P' : Params} (h : SameVal P P') (α : ℝ) (p : ℕ) : P'.M α p = P.M α p := by
  unfold Params.M Params.Γ; rw [h.ε, h.B]

section Two
variable {K : Finset (Fin L)} {Y Y' : GState L}

theorem zc_eq (e : LocIso K Y Y') (j : ASub K Y) (W : Finset (Fin L)) (u : Config L) :
    zc Y'.st (e.ea j).1 W u = zc Y.st j.1 W u := by
  funext i
  unfold zc
  rw [e.ea_book j]
  by_cases hi : i ∈ Y.st.part.phys (Y.st.atom j.1).book
  · have hiK : i ∈ K := j.2 (Finset.mem_union_left _ hi)
    by_cases hW : i ∈ W
    · simp only [MBL.splice, hi, hW, ↓reduceIte]
    · simp only [MBL.splice, hi, hW, ↓reduceIte, e.plus i hiK]
  · simp only [MBL.splice, hi, ↓reduceIte]

theorem sv_eq (e : LocIso K Y Y') (hv : ValAgree e) (j : ASub K Y) (W : Finset (Fin L)) (u : Config L) :
    sv Y'.st (e.ea j).1 W u = sv Y.st j.1 W u := by
  unfold sv
  rw [zc_eq e j W u, hv.atom j]

variable {P P' : Params}

/-- **Change of partition: the shell operators `A_t` of a principal inside `K` are equal as operators on the
chain.** -/
theorem A_eq (e : LocIso K Y Y') (hv : ValAgree e) (hb : Book Y) (hb' : Book Y') (g : OSub K Y)
    (hsup : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry g.1).book) (Y.st.ord.entry g.1).op)
    (hcl : AllClos (Y.st.part.phys (Y.st.ord.entry g.1).book) K Y)
    (hcl' : AllClos (Y.st.part.phys (Y.st.ord.entry g.1).book) K Y')
    (hχ : P'.χ = P.χ) (hw : Weak.win P' Y'.st (e.eo g).1 = Weak.win P Y.st g.1)
    (u : ShellIx (ASub K Y)) (hu : AdmQ Y.st g.1 (smap Subtype.val u)) :
    Weak.A P' Y'.st (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) =
      Weak.A P Y.st g.1 (smap Subtype.val u) := by
  have hop : (Y'.st.ord.entry (e.eo g).1).op = (Y.st.ord.entry g.1).op := hv.ord g
  have hgoff : Weak.goff Y'.st (e.eo g).1 = Weak.goff Y.st g.1 := by
    unfold Weak.goff Weak.gd; rw [hop]
  have hfd : Weak.fd P' Y'.st (e.eo g).1 = Weak.fd P Y.st g.1 := by
    unfold Weak.fd; rw [hχ, hw]
  have hphys := e.eo_book g
  have hB := hb.ord g.1
  have hB' := hb'.ord (e.eo g).1
  have hwin := winIn_of_admQ hb g u hu
  unfold Weak.A
  congr 1
  ext x y
  rw [pv_eq_ker, pv_eq_ker, Transfer.pull_ofScalar_lift, Transfer.pull_ofScalar_lift, hgoff, hfd]
  by_cases h0 : Weak.goff Y.st g.1 x y = 0
  · rw [h0, mul_zero, mul_zero]
  · congr 2
    have hag := goff_agree Y.st hsup h0
    have hag' : ∀ i ∉ Y'.st.part.phys (Y'.st.ord.entry (e.eo g).1).book, x i = y i := by
      rw [hphys]; exact hag
    have h1 : smap Subtype.val (smapEquiv e.ea u) = smap (fun j => (e.ea j).1) u := smap_smap _ _ _
    rw [h1]
    apply ker_congr (Weak.frame Y.st g.1) (Weak.frame Y'.st (e.eo g).1) _ Subtype.val
      (fun j => (e.ea j).1) u
    intro l r hl hr
    have hW : winS Y'.st.part (Y'.st.ord.entry (e.eo g).1).book l r =
        winS Y.st.part (Y.st.ord.entry g.1).book l r :=
      winS_eq e.cells hB.1 hB'.1 hphys (hwin.mono hl hr)
    have hΔ : ∀ j : ASub K Y, (Weak.frame Y'.st (e.eo g).1).Δ (e.ea j).1 l r
        (Transfer.enc Y'.st.part x) (Transfer.enc Y'.st.part y) =
        (Weak.frame Y.st g.1).Δ j.1 l r (Transfer.enc Y.st.part x) (Transfer.enc Y.st.part y) := by
      intro j
      unfold Weak.frame
      rw [Δ_site, Δ_site, hW, sv_eq e hv j, sv_eq e hv j]
    refine ⟨?_, hΔ⟩
    unfold Weak.frame
    rw [gap_sub Y.st hB hag (fun j => aSupp Y j ⊆ K) hcl l r,
      gap_sub Y'.st hB' hag' (fun j => aSupp Y' j ⊆ K) (by rw [hphys]; exact hcl') l r]
    have key : ∀ (i1 : Fintype (ASub K Y')) (i2 : Fintype (ASub K Y)),
        (@Finset.univ _ i1).sum (fun j' : ASub K Y' =>
          (Y'.st.pvFrame (Y'.st.ord.entry (e.eo g).1).book).Δ j'.1 l r (Transfer.enc Y'.st.part x)
            (Transfer.enc Y'.st.part y)) =
        (@Finset.univ _ i2).sum (fun j : ASub K Y =>
          (Y.st.pvFrame (Y.st.ord.entry g.1).book).Δ j.1 l r (Transfer.enc Y.st.part x)
            (Transfer.enc Y.st.part y)) := by
      intro i1 i2
      exact Fintype.sum_equiv e.ea.symm _ _ (fun j' => by
        have h2 := hΔ (e.ea.symm j')
        rw [Equiv.apply_symm_apply] at h2
        exact h2)
    exact key _ _

/-- **Change of partition: the capped shells `Â_t` of a principal inside `K` are equal as operators on the
chain.** -/
theorem Ahat_eq (e : LocIso K Y Y') (hv : ValAgree e) (hm : SameMeta P P') (hs : SameVal P P') (hb : Book Y)
    (hb' : Book Y') (g : OSub K Y)
    (hsup : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry g.1).book) (Y.st.ord.entry g.1).op)
    (hcl : AllClos (Y.st.part.phys (Y.st.ord.entry g.1).book) K Y)
    (hcl' : AllClos (Y.st.part.phys (Y.st.ord.entry g.1).book) K Y')
    (hw : Weak.win P' Y'.st (e.eo g).1 = Weak.win P Y.st g.1)
    (u : ShellIx (ASub K Y)) (hu : AdmQ Y.st g.1 (smap Subtype.val u)) :
    Weak.Ahat P' Y'.st (e.eo g).1 (smap Subtype.val (smapEquiv e.ea u)) =
      Weak.Ahat P Y.st g.1 (smap Subtype.val u) := by
  have hA := A_eq e hv hb hb' g hsup hcl hcl' hs.χ hw u hu
  have hcr := crowded_iff e hm g
  unfold Weak.Ahat Weak.cap Weak.tM
  rw [hA, tGrade_eq e hm g u, tWeight_eq e hm g u, hs.M]
  by_cases hc : Weak.Crowded P Y.st g.1
  · simp only [hc, hcr.2 hc, ↓reduceIte]
  · simp only [hc, mt hcr.1 hc, ↓reduceIte]

/-- The window of a principal: the factor `rq` at its booking and the scale `δ` at its grade. -/
theorem win_eq (e : LocIso K Y Y') (hs : SameVal P P') (g : OSub K Y)
    (hrq : P'.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k) :
    Weak.win P' Y'.st (e.eo g).1 = Weak.win P Y.st g.1 := by
  unfold Weak.win
  rw [hrq, e.eo_grade, hs.δ]

end Two

end QLShell
