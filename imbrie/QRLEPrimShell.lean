import imbrie.QRLE
import imbrie.I1WPrim
import imbrie.QURLSmear
import imbrie.I1RLDefs
import imbrie.I1RPVal

/-! # QRLEPrimShell · the shells half of `LocPrimStmt`

`shellS P cs X i t = Σ_y wt cs X.plus y • Weak.A P {X with plus := y} i t`. Two states related inside `K`:
`Weak.A` is equal across `e` at the same plus label (`QLShell.A_eq` for the plus-modified states) and reads the
plus label only on `K` (`QULocShell.A_plus`). The weights `wt` of the two sides differ only in the plus label
(outside `K`) and the gates of the cores missing `K`; with pairwise disjoint cores neither is seen by a function
of the labels on `K` (`sum_wt_rel`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL PX PX.PW

namespace QRLE
open I1WPrim QURLSmear I1RLDefs I1RPVal

variable {L : ℕ}

/-! ## 1. The weights -/

/-- The product of the core factors. -/
def prodFac (z ℓ : Config L) (cs : Units L) : ℝ := (cs.map (fac z ℓ)).prod

/-- The cores meeting `S`. -/
def keepU (S : Finset (Fin L)) (cs : Units L) : Units L :=
  cs.filter fun c => decide (c.1 ∩ S).Nonempty

/-- The union of the cores missing `S`. -/
def missU (S : Finset (Fin L)) : Units L → Finset (Fin L)
  | [] => ∅
  | c :: rest => if (c.1 ∩ S).Nonempty then missU S rest else c.1 ∪ missU S rest

/-- **A change of the plus label off `S`** is not seen by a function of the labels on `S`. -/
theorem sum_wt_translate (cs : Units L) (S : Finset (Fin L)) (z z' : Config L)
    (hz : ∀ i ∈ S, z' i = z i) (G : Config L → ℂ)
    (hG : ∀ ℓ ℓ' : Config L, (∀ i ∈ S, ℓ i = ℓ' i) → G ℓ = G ℓ') :
    ∑ ℓ, ((wt cs z' ℓ : ℝ) : ℂ) * G ℓ = ∑ ℓ, ((wt cs z ℓ : ℝ) : ℂ) * G ℓ := by
  have key : ∀ (n : Finset (Fin L)) (ℓ : Config L), agree n z' (ℓ + (z' - z)) = agree n z ℓ := by
    intro n ℓ
    unfold agree
    have h2 : ∀ a b c : Fin 2, a + (c - b) = c ↔ a = b := by decide
    simp only [Pi.add_apply, Pi.sub_apply, h2]
  have hw : ∀ ℓ, wt cs z' (ℓ + (z' - z)) = wt cs z ℓ := by
    intro ℓ
    unfold wt
    simp only [key]
  refine (Fintype.sum_equiv (Equiv.addRight (z' - z)) _ _ fun ℓ => ?_).symm
  show ((wt cs z ℓ : ℝ) : ℂ) * G ℓ = ((wt cs z' (ℓ + (z' - z)) : ℝ) : ℂ) * G (ℓ + (z' - z))
  rw [hw]
  congr 1
  apply hG
  intro i hi
  simp [hz i hi]

theorem sum_red (S : Finset (Fin L)) (z : Config L) :
    ∀ (cs : Units L) (n : Finset (Fin L)) (G : Config L → ℂ),
      cs.Pairwise (fun c c' => Disjoint c.1 c'.1) → (∀ c ∈ cs, Disjoint n c.1) →
      (∀ c ∈ cs, ¬ (c.1 ∩ S).Nonempty → ∀ x ∈ c.1, ∀ ℓ, G (flipAt x ℓ) = G ℓ) →
      ∑ ℓ, ((prodFac z ℓ cs * agree n z ℓ : ℝ) : ℂ) * G ℓ =
        ∑ ℓ, ((prodFac z ℓ (keepU S cs) * agree (n ∪ missU S cs) z ℓ : ℝ) : ℂ) * G ℓ := by
  intro cs
  induction cs with
  | nil =>
    intro n G _ _ _
    simp [keepU, missU]
  | cons c rest ih =>
    intro n G hd hn hG
    have hdc : ∀ c' ∈ rest, Disjoint c.1 c'.1 := (List.pairwise_cons.1 hd).1
    have hdr := (List.pairwise_cons.1 hd).2
    have hnr : ∀ c' ∈ rest, Disjoint n c'.1 := fun c' hc' => hn c' (List.mem_cons_of_mem _ hc')
    by_cases hS : (c.1 ∩ S).Nonempty
    · have hk : keepU S (c :: rest) = c :: keepU S rest := by
        simp [keepU, hS]
      have hm : missU S (c :: rest) = missU S rest := by simp [missU, hS]
      rw [hk, hm]
      have h1 := ih n (fun ℓ => ((fac z ℓ c : ℝ) : ℂ) * G ℓ) hdr hnr (by
        intro c' hc' hc'S x hx ℓ
        have hx' : x ∉ c.1 := fun h => Finset.disjoint_left.1 (hdc c' hc') h hx
        show ((fac z (flipAt x ℓ) c : ℝ) : ℂ) * G (flipAt x ℓ) = ((fac z ℓ c : ℝ) : ℂ) * G ℓ
        simp only [fac, agree_flip hx']
        rw [hG c' (List.mem_cons_of_mem _ hc') hc'S x hx ℓ])
      have e1 : ∀ ℓ, ((prodFac z ℓ (c :: rest) * agree n z ℓ : ℝ) : ℂ) * G ℓ =
          ((prodFac z ℓ rest * agree n z ℓ : ℝ) : ℂ) * (((fac z ℓ c : ℝ) : ℂ) * G ℓ) := by
        intro ℓ
        simp only [prodFac, List.map_cons, List.prod_cons]
        push_cast
        ring
      have e2 : ∀ ℓ, ((prodFac z ℓ (c :: keepU S rest) * agree (n ∪ missU S rest) z ℓ : ℝ) : ℂ) * G ℓ =
          ((prodFac z ℓ (keepU S rest) * agree (n ∪ missU S rest) z ℓ : ℝ) : ℂ) *
            (((fac z ℓ c : ℝ) : ℂ) * G ℓ) := by
        intro ℓ
        simp only [prodFac, List.map_cons, List.prod_cons]
        push_cast
        ring
      simp only [e1, e2]
      exact h1
    · have hk : keepU S (c :: rest) = keepU S rest := by
        simp [keepU, hS]
      have hm : missU S (c :: rest) = c.1 ∪ missU S rest := by simp [missU, hS]
      rw [hk, hm]
      have hnc : Disjoint n c.1 := hn c List.mem_cons_self
      set R : Config L → ℝ := fun ℓ => prodFac z ℓ rest * agree n z ℓ with hR
      have hRf : ∀ x ∈ c.1, ∀ ℓ, R (flipAt x ℓ) = R ℓ := by
        intro x hx ℓ
        simp only [hR, prodFac]
        have hp : (rest.map (fac z (flipAt x ℓ))).prod = (rest.map (fac z ℓ)).prod := by
          congr 1
          refine List.map_congr_left fun c' hc' => ?_
          have hx' : x ∉ c'.1 := Finset.disjoint_left.1 (hdc c' hc') hx
          simp only [fac, agree_flip hx']
        rw [hp, agree_flip (fun h => Finset.disjoint_left.1 hnc h hx)]
      have hblock := sum_block z c.1 (fun ℓ => ((R ℓ : ℝ) : ℂ) * G ℓ) fun x hx ℓ => by
        show ((R (flipAt x ℓ) : ℝ) : ℂ) * G (flipAt x ℓ) = ((R ℓ : ℝ) : ℂ) * G ℓ
        rw [hRf x hx ℓ, hG c List.mem_cons_self hS x hx ℓ]
      have hpow : (2 : ℂ) ^ c.1.card ≠ 0 := pow_ne_zero _ two_ne_zero
      have step : ∑ ℓ, ((prodFac z ℓ (c :: rest) * agree n z ℓ : ℝ) : ℂ) * G ℓ =
          ∑ ℓ, ((agree c.1 z ℓ : ℝ) : ℂ) * (((R ℓ : ℝ) : ℂ) * G ℓ) := by
        have e : ∀ ℓ, ((prodFac z ℓ (c :: rest) * agree n z ℓ : ℝ) : ℂ) * G ℓ =
            (c.2 : ℂ) * (((agree c.1 z ℓ : ℝ) : ℂ) * (((R ℓ : ℝ) : ℂ) * G ℓ)) +
              ((1 - c.2 : ℝ) : ℂ) / 2 ^ c.1.card * (((R ℓ : ℝ) : ℂ) * G ℓ) := by
          intro ℓ
          simp only [prodFac, List.map_cons, List.prod_cons, fac, hR]
          push_cast
          ring
        simp only [e]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hblock]
        field_simp
        push_cast
        ring
      rw [step]
      have hn' : ∀ c' ∈ rest, Disjoint (n ∪ c.1) c'.1 := fun c' hc' =>
        Finset.disjoint_union_left.2 ⟨hnr c' hc', hdc c' hc'⟩
      have h1 := ih (n ∪ c.1) G hdr hn' (fun c' hc' => hG c' (List.mem_cons_of_mem _ hc'))
      have e3 : ∀ ℓ, ((agree c.1 z ℓ : ℝ) : ℂ) * (((R ℓ : ℝ) : ℂ) * G ℓ) =
          ((prodFac z ℓ rest * agree (n ∪ c.1) z ℓ : ℝ) : ℂ) * G ℓ := by
        intro ℓ
        simp only [hR, agree_union]
        push_cast
        ring
      simp only [e3]
      rw [h1, Finset.union_assoc]

theorem freeOf_congr {cs cs' : Units L} (h : cs.map Prod.fst = cs'.map Prod.fst) :
    freeOf cs = freeOf cs' := by
  ext i
  simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and]
  have : ∀ (l : Units L), (∀ c ∈ l, i ∉ c.1) ↔ ∀ s ∈ l.map Prod.fst, i ∉ s := by
    intro l
    simp
  rw [this cs, this cs', h]

/-- Relation between the units of the two sides: the same sites, the same gate on the cores meeting `S`. -/
def URel (S : Finset (Fin L)) (c c' : Finset (Fin L) × ℝ) : Prop :=
  c.1 = c'.1 ∧ ((c.1 ∩ S).Nonempty → c.2 = c'.2)

theorem urel_keep {S : Finset (Fin L)} {cs cs' : Units L} (h : List.Forall₂ (URel S) cs cs') :
    keepU S cs = keepU S cs' ∧ missU S cs = missU S cs' ∧ cs.map Prod.fst = cs'.map Prod.fst := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | @cons c c' l l' hc _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨hc1, hc2⟩ := hc
    have hS : (c.1 ∩ S).Nonempty ↔ (c'.1 ∩ S).Nonempty := by rw [hc1]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hs : (c.1 ∩ S).Nonempty
      · have hs' := hS.1 hs
        simp only [keepU, List.filter_cons, hs, hs', decide_true] at h1 ⊢
        have : c = c' := Prod.ext hc1 (hc2 hs)
        rw [this, h1]
      · have hs' : ¬ (c'.1 ∩ S).Nonempty := fun h => hs (hS.2 h)
        simpa [keepU, hs, hs'] using h1
    · by_cases hs : (c.1 ∩ S).Nonempty
      · simp [missU, hs, hS.1 hs, h2]
      · have hs' : ¬ (c'.1 ∩ S).Nonempty := fun h => hs (hS.2 h)
        simp [missU, hs', h2, hc1]
    · simp [h3, hc1]

/-- **The weights of two sides agree on a function of the labels on `S`** (cores pairwise disjoint). -/
theorem sum_wt_rel (S : Finset (Fin L)) {cs cs' : Units L} (hrel : List.Forall₂ (URel S) cs cs')
    (hd : cs.Pairwise (fun c c' => Disjoint c.1 c'.1)) (hd' : cs'.Pairwise (fun c c' => Disjoint c.1 c'.1))
    (z z' : Config L) (hz : ∀ i ∈ S, z' i = z i) (G : Config L → ℂ)
    (hG : ∀ ℓ ℓ' : Config L, (∀ i ∈ S, ℓ i = ℓ' i) → G ℓ = G ℓ') :
    ∑ ℓ, ((wt cs' z' ℓ : ℝ) : ℂ) * G ℓ = ∑ ℓ, ((wt cs z ℓ : ℝ) : ℂ) * G ℓ := by
  rw [sum_wt_translate cs' S z z' hz G hG]
  obtain ⟨h1, h2, h3⟩ := urel_keep hrel
  have hflip : ∀ c : Finset (Fin L) × ℝ, ¬ (c.1 ∩ S).Nonempty → ∀ x ∈ c.1, ∀ ℓ, G (flipAt x ℓ) = G ℓ := by
    intro c hc x hx ℓ
    apply hG
    intro i hi
    have hix : i ≠ x := by
      rintro rfl
      exact hc ⟨i, Finset.mem_inter.2 ⟨hx, hi⟩⟩
    exact flipAt_ne hix ℓ
  have hfree := freeOf_congr h3
  have e1 := sum_red S z cs (freeOf cs) G hd (fun c hc => by
    rw [Finset.disjoint_left]; intro i hi hic
    simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi c hc hic) (fun c _ hc => hflip c hc)
  have e2 := sum_red S z cs' (freeOf cs') G hd' (fun c hc => by
    rw [Finset.disjoint_left]; intro i hi hic
    simp only [freeOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi c hc hic) (fun c _ hc => hflip c hc)
  have a1 : ∀ (c : Units L), ∑ ℓ, ((wt c z ℓ : ℝ) : ℂ) * G ℓ =
      ∑ ℓ, ((prodFac z ℓ c * agree (freeOf c) z ℓ : ℝ) : ℂ) * G ℓ := fun c => rfl
  rw [a1, a1, e1, e2, h1, h2, hfree]

/-! ## 2. The plus-modified isomorphism -/

section Iso
variable {K : Finset (Fin L)} {Y Y' : GState L}

/-- The correspondence `e` carried to the states with the same new plus label. -/
def isoPlus (e : LocIso K Y Y') (y : Config L) :
    LocIso K (QULocShell.withPlus Y y) (QULocShell.withPlus Y' y) where
  k_eq := e.k_eq
  cells := e.cells
  plus := fun _ _ => rfl
  ea := e.ea
  ea_kind := e.ea_kind
  ea_book := e.ea_book
  eo := e.eo
  eo_grade := e.eo_grade
  eo_anchor := e.eo_anchor
  eo_weight := e.eo_weight
  eo_book := e.eo_book
  ep := e.ep
  ep_grade := e.ep_grade
  ep_anchor := e.ep_anchor
  ep_weight := e.ep_weight
  ep_book := e.ep_book
  ep_base := e.ep_base
  eg := e.eg
  eg_I := e.eg_I
  eg_n := e.eg_n
  eg_live := e.eg_live
  ep_orig := e.ep_orig

theorem valPlus (e : LocIso K Y Y') (hv : ValAgree e) (y : Config L) : ValAgree (isoPlus e y) :=
  ⟨hv.atom, hv.ord, hv.pend⟩

end Iso

/-! ## 3. The shells -/

theorem units_rel (K : Finset (Fin L)) (F : PP.Reg) (gt gt' : PP.Iv → ℝ × ℝ) (hgt : GtEq K gt gt') :
    List.Forall₂ (URel K) (coreUnits (L := L) F gt) (coreUnits (L := L) F gt') := by
  unfold coreUnits
  induction F.cores with
  | nil => exact List.Forall₂.nil
  | cons c l ih =>
    refine List.Forall₂.cons ⟨rfl, fun h => ?_⟩ ih
    exact (congrArg Prod.fst (hgt c.iv h)).symm

theorem units_disj (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) (hd : I1TCover.RegDisj F) :
    (coreUnits (L := L) F gt).Pairwise (fun c c' => Disjoint c.1 c'.1) := by
  unfold coreUnits
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} h => ?_) hd
  exact I1UBirth.disjoint_clip (L := L) h

/-- **The shells half of PRIM.** -/
theorem prim_shells {P P' : PX.Params} {Km K Zn Zn' : Finset (Fin L)} {x x' : I1WRun.WSt L}
    (_hKm : Km ⊆ K) (hv : QUZ.C.ValStZ P P' Km K Zn Zn' x.Y x'.Y)
    (hn : I1RPPass.NearOK P Km K x.Y) (hn' : I1RPPass.NearOK P' Km K x'.Y)
    (hd : I1TCover.RegDisj x.F) (hF : x'.F = x.F) (hgt : GtEq K x.gt x'.gt)
    (e : LocIso K x.Y x'.Y) (hva : ValAgree e) (g : OSub K x.Y)
    (hg : x.Y.st.part.phys (x.Y.st.ord.entry g.1).book ⊆ Km) :
    (∀ u : ShellIx (ASub K x.Y), I1RPShell.AdmQ x.Y.st g.1 (I1QNat.smap Subtype.val u) →
      shellS P' (coreUnits x'.F x'.gt) x'.Y.st (e.eo g).1
          (I1QNat.smap Subtype.val (I1QNat.smapEquiv e.ea u)) =
        shellS P (coreUnits x.F x.gt) x.Y.st g.1 (I1QNat.smap Subtype.val u)) ∧
    ∀ t ∈ Weak.shells x.Y.st g.1,
      MFI.SupportedOn (x.Y.st.part.phys (Weak.layer x.Y.st (x.Y.st.ord.entry g.1).book))
        (shellS P (coreUnits x.F x.gt) x.Y.st g.1 t) := by
  have hb := hn.book
  have hb' := hn'.book
  have hsup : MFI.SupportedOn (x.Y.st.part.phys (x.Y.st.ord.entry g.1).book) (x.Y.st.ord.entry g.1).op :=
    hv.z.ordIn g.1 (hg.trans hv.hK)
  have hcl : QLShell.AllClos (x.Y.st.part.phys (x.Y.st.ord.entry g.1).book) K x.Y := fun j hj =>
    hv.clos j (hj.mono (Finset.inter_subset_inter_left hg))
  have hcl' : QLShell.AllClos (x.Y.st.part.phys (x.Y.st.ord.entry g.1).book) K x'.Y := fun j hj =>
    hv.clos' j (hj.mono (Finset.inter_subset_inter_left hg))
  refine ⟨fun u hu => ?_, fun t ht => ?_⟩
  · set t := I1QNat.smap Subtype.val u with ht
    have hts : t ∈ Weak.shells x.Y.st g.1 := (I1RPShell.mem_shells_iff _ _ _).2 hu
    have hrq := hv.rq e g hg
    have hA : ∀ y : Config L,
        Weak.A P' { x'.Y.st with plus := y } (e.eo g).1 (I1QNat.smap Subtype.val (I1QNat.smapEquiv e.ea u)) =
          Weak.A P { x.Y.st with plus := y } g.1 t := fun y =>
      QLShell.A_eq (P := P) (P' := P') (isoPlus e y) (valPlus e hva y) ⟨hb.ord, hb.anchor, hb.pos⟩
        ⟨hb'.ord, hb'.anchor, hb'.pos⟩ g hsup hcl hcl' hv.sv.χ
        (QLShell.win_eq (isoPlus e y) hv.sv g hrq) u ((I1RPShell.mem_shells_iff _ _ _).1 hts)
    have hG : ∀ ℓ ℓ' : Config L, (∀ i ∈ K, ℓ i = ℓ' i) →
        Weak.A P { x.Y.st with plus := ℓ } g.1 t = Weak.A P { x.Y.st with plus := ℓ' } g.1 t := fun ℓ ℓ' h =>
      QULocShell.A_plus P x.Y hb g.1 g.2 hsup hcl t hts ℓ' ℓ h
    unfold shellS
    simp only [hF]
    ext s s'
    rw [Matrix.sum_apply, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, hA]
    have := sum_wt_rel K (units_rel K x.F x.gt x'.gt hgt) (units_disj x.F x.gt hd)
      (units_disj x.F x'.gt hd) x.Y.st.plus x'.Y.st.plus (fun i hi => e.plus i hi)
      (fun y => Weak.A P { x.Y.st with plus := y } g.1 t s s') (fun ℓ ℓ' h => by rw [hG ℓ ℓ' h])
    simpa [Complex.real_smul] using this
  · have hbk := hb.ord g.1
    have hc : ∀ j ∈ t.conns, PV.IsIval (x.Y.st.atom j).book := by
      intro j hj
      have hcn := I1RPShell.conn_of_admQ ((I1RPShell.mem_shells_iff _ _ _).1 ht) j hj
      exact (hb.pos j (I1RPShell.conn_meets hbk hcn).1).2
    have h1 := I1MSupp.shellS_supp P (coreUnits x.F x.gt) t hbk hsup hc
    exact MFI.SupportedOn.mono h1 (x.Y.st.part.phys_mono (I1MSupp.tBook_sub_layer hbk ht))

end QRLE
