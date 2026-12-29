---
title: "Le crible de Selberg n'est pas optimal au niveau 2 en dimension 2"
author: "Abraham Brakha"
subtitle: "Preuve proposée du 28 décembre 2026, révision du 29 décembre"
---

> **Statut et usage des IA.** Ce texte propose une preuve complète ; aucun mathématicien
> ne l'a encore lue. La preuve a été trouvée et rédigée avec l'aide de systèmes d'IA
> (ChatGPT d'OpenAI et Claude d'Anthropic), sous la direction de l'auteur, puis relue
> quatre fois par des IA (dont deux relectures à l'aveugle), sans erreur relevée. Les
> théorèmes A et B sont vérifiés en Lean 4 ; la comparaison des définitions avec les textes
> de H. Li et de Ford a été faite par une IA, non par un humain. La valeur de référence
> $2e^{2\gamma}$ (constante du Λ² de Selberg dans cette convention), qu'aucune source
> consultée n'énonce telle quelle, est démontrée à l'annexe A ; deux maillons de l'annexe
> sont vérifiés en Lean, les parties poissoniennes ne le sont pas. Aucun antécédent n'a été
> trouvé dans le périmètre bibliographique consulté (§ 15) ; les *Lectures on Sieves* de
> Selberg (Collected Papers II) et *Opera de Cribro* (Friedlander–Iwaniec) n'ont pas pu être
> consultés. Le rapprochement avec la conjecture de Selberg (1950) dépend du cadre retenu.
> Une lecture experte reste nécessaire. Voir les §§ 15 et 16.

## 0. Énoncés et plan

Les estimations qui n'étaient qu'esquissées dans la note source (densité des poids de
sous-listes, coût de chaque pénalité, convergence des moyennes, nombre de cellules
suspectes) sont rédigées aux §§ 5–6. Les seuls énoncés importés sans démonstration sont classiques
et cités : la formule de Mertens et la condition de dimension pour les jumeaux (§ 11,
corollaire seulement), et l'optimalité du crible de Selberg en dimension 1 (§ 12,
contrôle seulement, pas dans la preuve). Le lemme de Descartes utilisé au § 6 est
démontré ici.

Notations : $\gamma$ est la constante d'Euler, $S_2:=2e^{2\gamma}$ est la constante du
crible de Selberg ($\Lambda^2$) en dimension 2 au niveau 2, $h_N:=\sum_{j\le N}1/j$.

**Théorème A (modèle harmonique).** Pour $K\ge1$, soit $\pi_K=\bigotimes_{j=1}^K
\mathrm{Pois}(2/j)$ sur $\mathbb N_0^K$ et $B_K=\binom{K+2}{2}$. Il existe des constantes
explicites $c_2>0$ et $K_0$ telles que, pour tout $K\ge K_0$ et toute loi de probabilité
$\mu$ sur $\mathbb N_0^K$ qui reproduit les moments binomiaux de $\pi_K$ jusqu'au poids
$2K$ (définitions au § 2, aucune borne sur les hauteurs),
$$B_K\,\mu(0)\le 1-c_2 .$$

**Théorème B (crible, convention de H. Li).** Dans le cadre défini au § 1,
$$F_2(2)\le(1-c_2)\,2e^{2\gamma}<2e^{2\gamma}.$$

**Corollaire C (jumeaux).** Le crible seul (information « de niveau 2 » sur $n(n+2)$)
donne $\#\{p\le x:\ p+2\text{ premier}\}\le(8(1-c_2)+o(1))\,\mathfrak S_2\,x/\log^2x$,
au lieu du $8$ de Selberg (1947–1950).

Les constantes : $r=10^{18}$, $p=10^{-100r}$, $M=10^{101r}$, $n$ est le plus petit
entier impair $\ge 2^{M^4}$, puis
$$c_2=p\,n^{-3n-8},\qquad K_0=n^{10}.$$
Ces valeurs sont extrêmes. Ordre de grandeur de $c_2$ :
$\log_{10}(1/c_2)\approx3n\log_{10}n$, avec $\log_{10}n\approx M^4\log_{10}2$
et $\log_{10}(M^4)=4{,}04\cdot10^{20}=10^{20{,}606}$ ; donc
$$c_2\approx10^{-10^{10^{10^{20{,}6}}}}\qquad(\text{une tour de quatre }10).$$
Le § 9 montre que cette construction ne peut pas donner plus que $10^{46}n^{-n}$, qui
est du même ordre de tour : la petitesse de $c_2$ tient à la construction, non à une perte
dans l'analyse. Le gain est positif mais infinitésimal (§ 13).

**Plan.** § 1 cadre exact. § 2 modèle harmonique et dualité. § 3 tableau des
paramètres et de leur ordre. § 4 construction du polynôme. § 5 estimations de moyenne. § 6 lemme des indices suspects (version effective). § 7 plateau
et réflexion. § 8 recouvrement. § 9 fin de la preuve du théorème A. § 10 passage au
crible. § 11 conséquences. § 12 contrôles (dimension 1, parité, minorant 88,71 %).
§ 13 ce que le résultat ne dit pas. § 14 historique des corrections. § 15 antériorité.
§ 16 usage des IA.

**Idée de la preuve.** Le majorant de Selberg est $Q^2/B^2$, où $Q$ est un polynôme
de poids $K$. Il est optimal si et seulement si une loi admissible peut se concentrer sur
les zéros de $Q$. On exhibe un événement de probabilité positive sous la loi de
référence $\pi$ sur lequel $Q$ est forcément un entier non nul multiple d'un grand $A$.
On retranche de $Q^2$ un petit polynôme de poids $\le2K$, positif seulement sur cet
événement : le majorant reste positif et sa moyenne baisse, d'une quantité qui est la
même sous $\pi$ et sous toute loi admissible, puisqu'elle ne dépend que des moments. L'ingrédient propre à la dimension 2
est une covariance : en dimension 2, les moments bas forcent avec probabilité positive
une somme de petites longueurs au-dessus de $1/2$, ce qui est impossible en dimension 1.

---

## 1. Cadre exact du crible

### 1.1 Définition de $F_\kappa(s)$ (convention de Li ; cadre (Ω) de Ford)

Soit $(a_m)_{m\ge1}$ une suite finie de réels $\ge0$, $z\ge2$, $P(z)=\prod_{p\le z}p$,
$$S(z)=\sum_{(m,P(z))=1}a_m,\qquad A_d=\sum_{d\mid m}a_m=X_0\,g(d)+r_d\quad(d\mid P(z)),$$
où $X_0>0$ et $g$ est multiplicative, $g(1)=1$, $0\le g(p)<1$. On pose
$\ell_p=-\log(1-g(p))$ et $V(z)=\prod_{p\le z}(1-g(p))$. **Condition de dimension
$\kappa$ (unilatérale)** : pour une constante $B_0>0$,
$$\sum_{w\le p\le y}\ell_p\le\kappa\log\frac{\log y}{\log w}+\frac{B_0}{\log w}\qquad
(2\le w\le y\le z).\tag{Ω}$$

**Définition.** $F_\kappa(s)$ est la borne inférieure des $D$ tels que : pour tout
$B_0>0$, il existe $C$ et $z_0$ (dépendant de $D,\kappa,s,B_0$) tels que, pour tout
$z\ge z_0$ et *toute* donnée $(a,g,X_0)$ vérifiant (Ω),
$$S(z)\le D\,X_0V(z)+C\sum_{d\mid P(z),\ d\le z^{s}}|r_d| .$$

C'est la définition de H. Li [Li, p. 1–2, (1) et la définition qui suit le
théorème 1.1] ; Ford [Fo, p. 4–5 et 18] emploie les mêmes conditions (g), (r), (Ω), mais
ne définit pas $F_\kappa$ (sa définition abstraite, p. 37, est celle de la limite de
crible $\beta(\kappa)$) : notre $F_\kappa$ est celui de Li.

*La valeur de référence $2e^{2\gamma}$.* Cette valeur n'est écrite telle quelle ni chez Li
ni chez Ford ; elle est démontrée à l'annexe A.
Posons $S_\kappa=e^{\kappa\gamma}\Gamma(\kappa+1)$, et appelons *Λ² de niveau $z^2$* tout
choix de réels $\lambda_d$ ($d\mid P(z)$, $\lambda_1=1$, $\lambda_d=0$ pour $d>z$), qui donne
$S(z)\le X_0G(\lambda)+\sum_d\rho_dr_d$ avec $G(\lambda)=\sum\lambda_{d_1}\lambda_{d_2}g([d_1,d_2])$.
(1) *Le Λ² ne fait pas mieux que $S_\kappa$.* Pour $g(p)=\kappa/p$ ($p>2\kappa$), $g(p)=0$
sinon (la donnée de Li, p. 25), et $a_m=X_0V(z)h(m)$ pour $m\mid P(z)$, on a $r_d=0$ pour
tout $d\mid P(z)$, $S(z)=X_0V(z)$, et pour tout Λ² de niveau $z^2$ :
$X_0G(\lambda)\ge X_0V(z)/\mathbb P(N\le z)=(S_\kappa-o(1))X_0V(z)$, où $N$ est le produit
des premiers $p\le z$ tirés indépendamment avec probabilité $g(p)$ (forme quadratique de
Selberg minorée par $1/J$ ; $JV=\mathbb P(N\le z)\to e^{-\kappa\gamma}/\Gamma(\kappa+1)$ par
comparaison avec le processus de Poisson d'intensité $\kappa\,dt/t$, dont la somme vérifie
$\mathbb P(Y\le u)=u^\kappa e^{-\kappa\gamma}/\Gamma(\kappa+1)$ pour $u\le1$).
(2) *La constante $S_\kappa$ est atteinte au sens de Li.* Sous la seule condition
unilatérale (Ω), $J(z)V(z)\ge e^{-\kappa\gamma}/\Gamma(\kappa+1)-o(1)$ uniformément (même
comparaison, dans l'autre sens) ; et un Λ² porté par les premiers $>z^h$, $d\le z^{1-\eta}$,
multiplié par des troncatures de Bonferroni sur les premiers $\le z^h$, a des coefficients de
restes bornés par $3^{2/h}$, un niveau $\le z^2$, et une constante $\le S_\kappa(1+o(1))$
quand $\eta,h\to0$. D'où $F_\kappa(2)\le S_\kappa$ au sens de Li. Cela règle les deux
décalages avec Ford (poids $3^{\omega(d)}$ du th. 4.1, densité bilatérale du th. 4.4), qui ne
portent que sur ce sens. Pour $\kappa=2$, la constante de Selberg dans cette convention est
donc exactement $2e^{2\gamma}$. Le sens (2) est aussi vérifié en Lean pour $\kappa=2$ (le
théorème B appliqué à $Q^2/B^2$ donne $F_2(2)\le2e^{2\gamma}$), ainsi que le cœur
algébrique de (1) (minoration de la forme quadratique). La phrase « strictement mieux que
Selberg » signifie : $F_2(2)\le(1-c_2)2e^{2\gamma}$ est strictement sous la constante du
Λ² de Selberg sur la classe de Li ; en particulier, sur la donnée de (1), notre crible bat
tout Λ² de niveau $z^2$ d'un facteur $1-c_2$. Elle ne compare pas notre crible aux
variantes « Λ² × Bonferroni » à paramètres fixés, dont il est lui-même un cas.

### 1.2 Classe de poids utilisée

La borne du théorème B est obtenue par un *crible majorant linéaire* : des réels
$(\lambda_d)_{d\mid P(z)}$ tels que

1. $\sum_{d\mid m}\lambda_d\ge \mathbf 1_{m=1}$ pour tout $m\mid P(z)$ (donc
   $\sum_{d\mid m}\lambda_d\ge0$ partout) ;
2. $\lambda_d=0$ si $d>z^{2-2j_0/D_0}$ (support strictement sous le niveau $z^2$) ;
3. $|\lambda_d|\le C_K$, une constante qui dépend de $K$ (donc de $D$), pas de $z$.

Ce n'est pas un crible quadratique de Selberg ($\lambda_d=\sum_{[d_1,d_2]=d}
\lambda_{d_1}\lambda_{d_2}$ avec $d_1,d_2\le\sqrt{z^2}$) : notre majorant est $Q^2$ moins
une correction, qui n'est pas un carré. Le Λ² de Selberg est un élément particulier de
la classe « linéaire de niveau $D=z^2$ » ; la construction en est un autre élément. Les
poids sont combinatoires (sommes de Bonferroni, comptages de sous-listes) et obtenus par
un couplage probabiliste explicite (§ 10). La définition de $F_\kappa$ ne restreint pas
la méthode : elle quantifie sur l'existence d'une inégalité, et on en exhibe une.

### 1.3 Lien avec les $k$-uplets et le niveau $D=x^\theta$

Le niveau est $D=z^s$ ; à $s=2$, $z=D^{1/2}$. Dans une application où l'on sait contrôler
$\sum_{d\le D}|r_d|$ pour $D=x^{\theta}$ (par exemple $\theta=1-\varepsilon$ pour la suite
polynomiale $\prod_i(n+h_i)$, dont les restes sont trivialement bornés ; $\theta=1/2$
quand il faut Bombieri–Vinogradov), on prend $z=x^{\theta/2}$. Comme les $\lambda_d$
sont bornés et portés par $d\le D$, le terme d'erreur est
$O_K\big(\sum_{d\le D}|r_d|\big)$, négligeable dès que le niveau de répartition $D$ est
acquis. Le cadre des $k$-uplets est un cas particulier : $g(p)=\nu(p)/p$ vérifie (Ω) avec
$\kappa=k$ (Mertens). Le résultat se lit donc ainsi : à niveau $D$ donné, quel que soit
$\theta$, la constante de Selberg est multipliée par $1-c_2$. Pour $\kappa=2$ et
$\theta=1$ (jumeaux) on passe de $8$ à $8(1-c_2)$ ; pour $\theta=1/2$ de $32$ à
$32(1-c_2)$ (constante de Selberg $2^\kappa\kappa!\,\theta^{-\kappa}$).

### 1.4 Autres conventions

La convention de Selberg et Brady (κ(p) fixé, restes ponctuels, densité bilatérale)
est différente. La classe (Ω) étant au moins aussi large, un majorant au sens de Li
s'applique à toute donnée de cette autre classe qui vérifie (Ω) avec restes contrôlés ;
dans le sens utile (majorant), c'est immédiat dès que la donnée vérifie (Ω) et que son
terme d'erreur domine $\sum_{d\mid P(z),\,d\le z^2}|r_d|$ (par exemple $|r_d|\le\kappa(d)$) :
une borne supérieure valable sur une classe plus large vaut sur la plus petite. Seule la
normalisation $X_0V(z)$ du terme principal est à confronter, ce qui n'est pas rédigé ici.
Dans le cadre de Maynard [Ma, (3.1)–(3.2)], la condition de densité bilatérale implique
(Ω), et le reste moyenné convient avec des $\lambda_d$ bornés ; la contrainte de hauteur
de Maynard ne joue que pour les minorants.

---

## 2. Le modèle harmonique et le principe de dualité

### 2.1 Notations

Fixons $K\ge1$. Un point $x=(x_1,\dots,x_K)\in\mathbb N_0^K$ est une *liste* : $x_j$
occurrences (« lettres ») de longueur $j$. Les occurrences sont distinguées même à
longueur égale. Pour $v\in\mathbb N_0^K$ :
$$A_v(x)=\prod_j\binom{x_j}{v_j},\qquad T(v)=\sum_j jv_j,\qquad |v|=\sum_jv_j,\qquad
b_v=\prod_j\frac{(2/j)^{v_j}}{v_j!}.$$
$A_v(x)$ est le nombre de sous-listes de $x$ de profil $v$. Un polynôme $P$ est *de
poids $\le L$* s'il est combinaison linéaire finie de $A_v$ avec $T(v)\le L$.
$\pi=\pi_K$ est la loi produit des $\mathrm{Pois}(2/j)$, $j\le K$ ; on a
$\pi(A_v)=b_v$. Une loi $\mu$ sur $\mathbb N_0^K$ est *admissible* si
$\mu(A_v)=b_v$ pour tout $v$ avec $T(v)\le2K$ (les moments existent et sont égaux) ;
aucune borne sur les $x_j$ n'est imposée.

### 2.2 Trois lemmes élémentaires

**Lemme 2.1 (translation).** Pour toute fonction $F$ sur $\mathbb N_0^K$ avec
$\pi(|F|)<\infty$ et tout $w$,
$\ \pi\big[A_w(x)F(x-w)\mathbf 1_{x\ge w}\big]=b_w\,\pi[F]$.

*Preuve.* Coordonnée par coordonnée, avec $\lambda=2/j$ et $y=x-w$ :
$\sum_{x\ge w}e^{-\lambda}\frac{\lambda^x}{x!}\binom xwF(x-w)=\frac{\lambda^w}{w!}
\sum_ye^{-\lambda}\frac{\lambda^y}{y!}F(y)$. $\square$

**Lemme 2.2 (produits).** (a) $A_v(x)A_u(x)$ est une combinaison à coefficients entiers
$\ge0$ de $A_w$ avec $\max(v,u)\le w\le v+u$, donc de poids $\le T(v)+T(u)$.
(b) $\binom{x}{v}\binom{x-v}{u}=\binom{v+u}{v}\binom{x}{v+u}$ coordonnée par coordonnée.
On définit, pour $g=\sum_ug_uA_u$, le *produit décalé*
$(A_v\star g)(x):=\sum_ug_u\binom{v+u}{v}A_{v+u}(x)$. Par (b),
$(A_v\star g)(x)=A_v(x)g(x-v)$ si $x\ge v$ et $=0$ sinon ; son poids est
$\le T(v)+\text{poids}(g)$.

*Preuve.* (a) : $\binom{x}{a}\binom{x}{b}=\sum_{c}\binom{c}{a}\binom{a}{c-b}
\binom{x}{c}$ (choisir d'abord la réunion). (b) : calcul direct des factorielles. $\square$

**Lemme 2.3 (dualité).** Si $P$ est de poids $\le2K$, $P\ge0$ sur $\mathbb N_0^K$ et
$P(0)\ge1$, alors $\mu(0)\le\pi(P)$ pour toute loi admissible $\mu$.

*Preuve.* $P\ge\mathbf 1_{\{0\}}$, donc $\mu(0)\le\mu(P)=\sum_wc_wb_w=\pi(P)$. $\square$

### 2.3 Le polynôme de Selberg

Avec une indéterminée $\tau$, posons
$$Q(x)=[\tau^K]\,(1-\tau)^{-3}\prod_{j=1}^K(1-\tau^j)^{x_j}
=\sum_{T(u)\le K}(-1)^{|u|}\binom{K-T(u)+2}{2}A_u(x).$$

**Lemme 2.4.** $Q$ est de poids $\le K$, $Q(0)=B:=B_K$, $Q$ est à valeurs entières,
et $\pi(A_vQ)=b_v\mathbf 1_{v=0}$ pour $T(v)\le K$. Donc $\pi(Q^2)=B$, et
$\mu(Q^2)=B$ pour toute loi admissible.

*Preuve.* Par le lemme 2.1, $\pi(A_vQ)=b_v[\tau^K](1-\tau)^{-3}\prod_j(1-\tau^j)^{v_j}
\,\pi\big[\prod_j(1-\tau^j)^{x_j}\big]$ et
$\pi[\prod_j(1-\tau^j)^{x_j}]=\exp(-2\sum_{j\le K}\tau^j/j)\equiv(1-\tau)^2
\pmod{\tau^{K+1}}$. Donc $\pi(A_vQ)=b_v[\tau^K](1-\tau)^{-1}R_v(\tau)$ avec
$R_v=\prod_j(1-\tau^j)^{v_j}$ de degré $T(v)\le K$ ; ce coefficient vaut $R_v(1)$,
nul si $v\ne0$, égal à 1 si $v=0$. Enfin $\pi(Q^2)=\sum_uq_u\pi(A_uQ)=q_0=B$. $\square$

Le majorant de Selberg est $P=Q^2/B^2$ : $\mu(0)\le\pi(P)=1/B$, soit $B\mu(0)\le1$.
Comme $e^{2h_K}/B\to2e^{2\gamma}$, c'est (§ 10) la constante $S_2$.

**Stratégie.** On construit pour chaque profil $v$ d'une famille finie $\mathcal V$ un
polynôme $\Phi_v$ de poids $\le2K$ tel que
(i) $\Phi_v\le1$ partout et $\Phi_v\le0$ hors de l'événement $\{x_{\le J}=v\}$ ;
(ii) $\Phi_v(x)>0\Rightarrow|Q(x)|\ge\sqrt{c'}$ avec $c'=(X/n^2)^4$ ;
(iii) $\pi(\Phi_v)\ge p\,b_v\,e^{-2h_J}$.
Alors $P_K=(Q^2-c'\sum_v\Phi_v)/B^2$ convient (§ 9).

---

## 3. Paramètres et ordre des choix

La dimension est $\kappa=2$. Tous les paramètres sont fixés numériquement dans
l'ordre du tableau ; chacun ne dépend que de ceux au-dessus de lui. Il n'y a aucune
relation du type $\rho=r^{-1/2}$ (la note générale d'origine en utilisait une ; elle ne
sert pas ici).

| ordre | symbole | valeur | rôle |
|---|---|---|---|
| 1 | $r$ | $10^{18}$ | taille du second marquage $U$ |
| 1 | $\rho$ | $10^{-12}$ | largeur de la fenêtre près de $1/2$ |
| 1 | $\eta$ | $10^{-22}$ | coupure du préfixe ($J=\lfloor\eta X\rfloor$) |
| 1 | $a,\ d$ | $a=\eta/2,\ d=1-2a$ | marge de visibilité ; $2a+d=1$ |
| 1 | $s,\ b$ | $s=32,\ b=2s+4=68$ | ordres de Bonferroni $s+2i$ ; poids des masques $\le bL_0$ |
| 1 | $N_0$ | $10^6$ | normalisation du sélecteur |
| 2 | $p$ | $10^{-100r}$ | gain unitaire visé avant pénalités |
| 3 | $M$ | $10^{101r}$ | plafond du nombre de sous-listes visibles |
| 4 | $\alpha$ | $10^{-102r}$ | zone exclue autour de $1/2$ |
| 5 | $n$ | impair, $n\ge 2^{M^4}$ ; $m=n-1$ | taille du premier paquet ; nombre de cellules |
| 6 | $K$ | $K\ge K_0=n^{10}$ | taille du modèle |
| 6 | $X,J,J'$ | $X=K/(1-a)$, $J=\lfloor\eta X\rfloor$, $J'=\lfloor J/(4b)\rfloor$ | échelle, coupures |

**Inégalités utilisées** (toutes vérifiées par ces valeurs ; numérotées pour renvoi) :

- (P1) $u_-:=(1/2-2\rho)/r\le\rho/5$ ;  (P2) $a<\rho/5$ ;  (P3) $2\alpha<0{,}3\rho$ et
  $\alpha<1/10$ ;
- (P4) $n>2/\alpha$ ;  (P5) $n>6/\eta$ ;  (P6) $5/n^2<\eta/4$ (d'où $a>5/n^2$) ;
  (P7) $1/n<\rho/10$ ;  (P8) $5/n^2+b\eta\le0{,}99\rho$ ;
- (P9) $2^{10^{12}}(0{,}995)^{0{,}03r}<1$ (car $0{,}005\cdot0{,}03r=1{,}5\cdot10^{14}>
  10^{12}\log2$) ;
- (P10) $z:=\sum_{i\ge0}e^2\,2^{s+2i}/(s+2i)!\le1{,}3\cdot10^{-25}$ ;
- (P11) $(8b)^2e^{z}\le3\cdot10^5$.

(P4)–(P8) sont satisfaites par $n\ge2^{M^4}$. L'ordre
« $r,\rho,\eta,s$ puis $p$ puis $M$ puis $\alpha$ puis $n$ puis $K$ » est imposé par le
§ 5.8 : le gain brut ne dépend que de la ligne 1 ; chaque pénalité est rendue plus petite
que $p$ par les choix suivants ; aucune pénalité n'est multipliée par le facteur du second
marquage.

---

## 4. Construction

### 4.1 Échelle et bandes

Une occurrence de longueur $j$ a le *poids normalisé* $j/X$. Le niveau autorisé est
$2K/X=2(1-a)=1+d$. On découpe :

- le *préfixe* : longueurs $j\le J$ (poids $\le\eta$) ;
- la *liste haute* $Y$ : les occurrences de longueur $j>J$ (poids dans $(\eta,1-a]$).

Bandes (en longueurs entières) :
$I=[X/n^2,2X/n^2]$, $\ L=[dX/n,\ dX/n+X/n^3]$, $\ I_U=[u_-X,u_+X]$ avec
$u_\pm=(1/2-2\rho)/r,\ (1/2-1{,}99\rho)/r$ ;
$\mathcal B_W=[0{,}01X,0{,}24X]$, $\mathcal B_Z=[0{,}01X,0{,}16X]$,
$\mathcal B_H=[X/2,(1/2+\rho)X]$. On a $I<L<J$ (par (P5) et $K$ grand) et
$I_U\subset(J,0{,}01X)$.

**Profils.** $\mathcal V$ est l'ensemble des $v$ portés par $I\cup L$ avec
$\sum_{j\in I}v_j=2$ et $\sum_{j\in L}v_j=n$. Pour $v\in\mathcal V$,
$T(v)/X\in[d,\ d+5/n^2]$ (deux lettres de poids $\le2/n^2$, $n$ lettres de poids
$\le d/n+1/n^3$).

### 4.2 Masques de Bonferroni

Pour un entier $L_0\ge1$, découpons $\{1,\dots,L_0\}$ en blocs
$\beta_i=(L_02^{-i-1},L_02^{-i}]$, $i\ge0$, de comptes $X_i=\sum_{j\in\beta_i}x_j$, et
posons $s_i=s+2i$ (pair),
$$U_i=\sum_{l=0}^{s_i}(-1)^l\binom{X_i}{l},\quad D_i=\binom{X_i}{s_i},\quad
U^+_{L_0}=\prod_iU_i,\quad U^-_{L_0}=\prod_iU_i-\sum_iD_i\prod_{h\ne i}U_h .$$

**Lemme 4.1.** (a) $U^-_{L_0}\le\mathbf 1_{\{x_{\le L_0}=0\}}\le U^+_{L_0}$ et
$U^+_{L_0}\ge0$. (b) $U^\pm_{L_0}$ sont de poids $\le bL_0$. (c)
$1-ze^z\le e^{2h_{L_0}}\pi(U^\pm_{L_0})\le e^z$, avec $z$ de (P10).

*Preuve.* L'identité $\sum_{l\le s}(-1)^l\binom{X}{l}=(-1)^s\binom{X-1}{s}$ ($X\ge1$)
donne, $s_i$ étant pair, $U_i=\binom{X_i-1}{s_i}\ge0$ si $X_i\ge1$ et $U_i=1$ si $X_i=0$ ;
d'où $0\le U_i-\mathbf 1_{X_i=0}\le D_i$. (a) : $U^+\ge\prod\mathbf 1_{X_i=0}$ (produit de
nombres $\ge$ indicatrices $\ge0$). Si tout est vide, $D_i=0$ et $U^-=1$. Sinon soit
$X_{i_0}\ge1$ : $U_{i_0}\le D_{i_0}$, donc $\prod U\le D_{i_0}\prod_{h\ne i_0}U_h\le
\sum_iD_i\prod_{h\ne i}U_h$, et $U^-\le0$. (b) : par Vandermonde, $\binom{X_i}{l}$ est
de poids $\le l\cdot L_02^{-i}$ ; $\sum_is_iL_02^{-i}\le L_0(2s+4)$. (c) : sous $\pi$
les $X_i$ sont des Poisson indépendants de paramètres $\lambda_i=\sum_{j\in\beta_i}2/j$,
avec $\lambda_i\le2$ (si $\beta_i$ contient les entiers $j_0\le j\le j_1$, alors
$j_1\le2j_0-1$ et $\sum1/j\le(j_1-j_0+1)/j_0\le1$), et $\sum_i\lambda_i=2h_{L_0}$.
$\pi(D_i)=\lambda_i^{s_i}/s_i!$, donc $\pi(U_i)e^{\lambda_i}\in[1,1+z_i]$ avec
$z_i=e^2 2^{s_i}/s_i!$, $\sum z_i=z$. Par indépendance
$e^{2h_{L_0}}\pi(U^+)\in[1,e^z]$ et
$e^{2h_{L_0}}\pi(D_i\prod_{h\ne i}U_h)\le z_ie^z$. $\square$

### 4.3 Le sélecteur et le second marquage

Sur une liste haute $Y$ on note
$$W=\sum_{j\in\mathcal B_W}\frac jXx_j,\quad Z=\sum_{j\in\mathcal B_Z}\frac jXx_j,\quad
C=\#\{\text{occ. de }Y\text{ de poids}<1/2\},\quad H=\#\{\text{occ. de poids dans }
\mathcal B_H/X\},$$
$$f=(W-0{,}51)Z-0{,}02(W^2+Z^3)-10^{-6}C-10^{6}H .$$
Soit $\mathcal U=\{w:\ w\text{ porté par }I_U,\ |w|=r\}$ (choix de $r$ occurrences de
$I_U$, appelés « marques »). On pose
$$G=\frac{1}{N_04^{r}}\sum_{w\in\mathcal U}A_w\star f ,\qquad
G_+=\frac{1}{N_04^{r}}\sum_{w}A_w\star(WZ),\qquad G_-=G_+-G .$$
Autrement dit $G(Y)=\frac{1}{N_04^r}\sum_Uf(Y\setminus U)$, la somme portant sur les
choix $U$ de $r$ occurrences de $Y$ dans $I_U$.

**Lemme 4.2.** (a) $G,G_\pm$ sont des polynômes de poids $\le(1-0{,}99\rho)X$, et
$G_\pm\ge0$ aux points entiers. (b) $G\le1$ partout. (c) Si $G(Y)>0$, alors $Y$ a au
moins $r$ occurrences dans $I_U$ et, pour *tout* choix $U$ :
$W(Y\setminus U)>0{,}51$, $H(Y)=0$ et $C(Y\setminus U)<10^{12}$.

*Preuve.* (a) $f$ est un polynôme de degré $\le3$ en les $x_j$ ($j>J$) ; en base $A$,
ses monômes sont de poids $\le\max(0{,}24+0{,}16,\ 2\cdot0{,}24,\ 3\cdot0{,}16,\
1/2+\rho)X=(1/2+\rho)X$ ($C$ ne compte que des lettres de poids $<1/2$). $A_w$ a poids
$\le ru_+X=(1/2-1{,}99\rho)X$. Lemme 2.2(b) : total $\le(1-0{,}99\rho)X$. Positivité de
$G_+$ et de $G_-=\frac1{N_04^r}\sum_U[0{,}51Z+0{,}02(W^2+Z^3)+10^{-6}C+10^6H]$ : termes
$\ge0$. (b),(c) Les lettres de $I_U$ ont un poids $<0{,}01$ : elles n'entrent ni dans
$W$, ni dans $Z$, ni dans $H$, seulement dans $C$, et $C(Y\setminus U)=C(Y)-r$ pour tout
$U$. Donc $f(Y\setminus U)=:f_0$ ne dépend pas de $U$. Si $Y$ a moins de $r$ occurrences
dans $I_U$, $G=0$. Si $f_0\le0$, $G\le0$. Si $f_0>0$ : comme $WZ-0{,}02W^2\le
Z^2/(4\cdot0{,}02)$ et $\max_{Z\ge0}(12{,}5Z^2-0{,}02Z^3)=4\cdot12{,}5^3/(27\cdot0{,}02^2)
<7{,}24\cdot10^5$, on a $f_0<7{,}24\cdot10^5<N_0$, $10^{-6}C<7{,}24\cdot10^5$ donc
$C<10^{12}$, $H=0$, et $(W-0{,}51)Z>0$ donc $W>0{,}51$. Le nombre $N_U$ d'occurrences
de $Y$ dans $I_U$ vérifie $N_U-r\le C<10^{12}\le r$, donc le nombre de choix est
$\binom{N_U}{r}\le2^{2r}$ et $G\le f_0/N_0<1$. $\square$

### 4.4 Pénalités

Une sous-liste de $Y$ (ensemble d'occurrences) de poids $\sigma$ est *visible* si
$\sigma\le1-a$. *Cellules* : $\mathcal C_i=[a+id/n,\ a+(i+1)d/n)$, $0\le i\le m$ ;
elles recouvrent $[a,1-a)$. On définit, toutes comptées comme des sommes de $A_w$
(ou de factorielles descendantes) à coefficients $\ge0$ :

1. $R_1=\frac1M\#\{\text{sous-listes visibles de }Y,\ \text{vide comprise}\}$ ;
2. $R_2=\#\{$sous-listes visibles non vides de poids $\sigma$ avec
   $|\sigma-1/2|\le2\alpha$ ou $|\sigma-(a+id/n)|\le8/n^2$ pour un $0\le i\le n\}$ ;
3. $R_3=$ nombre des $(l;y_1,\dots,y_l;c;t)$ où $1\le l\le\lceil1/\eta\rceil$,
   $(y_1,\dots,y_l)$ est un $l$-uplet ordonné d'occurrences distinctes de $Y$ de poids
   total $\le1-a$, $c\in\{-1,1,2\}^l$, $t\in\{0,1\}$, et
   $\big|\sum_ic_iy_i-t\big|\le10/n$ ($y_i$ désignant aussi le poids) ;
4. $R_4=\#\{$sous-listes visibles non vides de poids dans $\mathcal C_i\cup\mathcal
   C_{m-i}$ pour un indice suspect $i\}$ (indices suspects : § 6, à $M,\alpha,m$ fixés).

$R=R_1+R_2+R_3+R_4$. Chaque terme est un polynôme de poids $\le(1-a)X=K$
(le nombre de $l$-uplets ordonnés distincts de longueurs données est
$\prod_j(x_j)_{m_j}=\prod_jm_j!\binom{x_j}{m_j}$). $R_2,R_3,R_4$ sont à valeurs
entières $\ge0$.

### 4.5 Le correcteur $\Phi_v$

Pour $v\in\mathcal V$, avec la convention du produit décalé (lemme 2.2(b)),
$$\Phi_v=A_v\star\Big[U^-_J\,G_+-U^+_J\,G_--U^+_{J'}\,R\Big],$$
où les masques portent sur les longueurs $\le J$ (resp. $\le J'$) et $G_\pm,R$ sur $Y$.

**Lemme 4.3.** (a) $\Phi_v$ est de poids $\le2K$. (b) Si $x_{\le J}\ne v$, alors
$\Phi_v(x)\le0$. (c) Si $x_{\le J}=v$, alors $\Phi_v(x)=G(Y)-R(Y)\le1$. (d) $\Phi_v(0)=0$.

*Preuve.* (a) Terme $G$ : $T(v)+bJ+(1-0{,}99\rho)X\le X(d+5/n^2+b\eta+1-0{,}99\rho)
\le X(1+d)=2K$ par (P8). Terme $R$ : $bJ'\le J/4\le\eta X/4$, total
$\le X(d+5/n^2+\eta/4+1-a)=X(1+d-\eta/4+5/n^2)<2K$ par (P6). (b) Si $x\not\ge v$,
$\Phi_v(x)=0$. Sinon $(x-v)_{\le J}\ne0$ : $U^-_J(x-v)\le0$, $U^\pm\ge0$, $G_\pm,R\ge0$,
$A_v(x)\ge1$, donc $\Phi_v(x)\le0$. (c) $A_v(v+\cdot)=1$ sur les coordonnées
$\le J$ et $U^\pm(0)=1$ ; $G\le1$, $R\ge0$. (d) $A_v(0)=0$ car $v\ne0$. $\square$

---

## 5. Estimations de moyenne

On suppose $K\ge K_0=n^{10}$ ; toutes les conditions « $X$ assez grand » ci-dessous sont
alors satisfaites (elles demandent au plus $X\ge n^4$ et
$X\ge10^{4\cdot10^{22}}$, ce que $K\ge n^{10}$ et $n\ge2^{M^4}$ garantissent).

### 5.1 Factorisation

**Lemme 5.1.** $\pi(\Phi_v)=b_v\big[\pi(U^-_J)\pi(G_+)-\pi(U^+_J)\pi(G_-)-
\pi(U^+_{J'})\pi(R)\big]$.

*Preuve.* Lemme 2.1 avec $w=v$, puis indépendance sous $\pi$ des coordonnées $\le J$
(masques) et $>J$ ($G_\pm,R$). $\square$

### 5.2 Masques

Par le lemme 4.1(c) et $h_J-h_{J'}\le\log(J/J')\le\log(8b)$ (car $J\ge8b$) :
$e^{2h_J}\pi(U^+_{J'})\le(8b)^2e^z\le3\cdot10^5$ (P11). D'où
$$e^{2h_J}\frac{\pi(\Phi_v)}{b_v}\ge\pi(G)-ze^z\big(\pi(G_+)+\pi(G_-)\big)-3\cdot10^5
\pi(R).\tag{5.1}$$

### 5.3 Le facteur du second marquage

**Lemme 5.2.** $\pi(G)=\Lambda_r\,\pi(f)$ et $\pi(G_+)+\pi(G_-)=\Lambda_r\,\pi(|f|_+)$,
où $\Lambda_r=\lambda_U^r/(r!\,N_04^r)$, $\lambda_U=\sum_{j\in I_U}2/j$, et $|f|_+$ est
la somme des valeurs absolues des six termes de $f$.

*Preuve.* Lemme 2.1 pour chaque $w\in\mathcal U$ et $\sum_{w\in\mathcal U}b_w=
\lambda_U^r/r!$ (formule multinomiale). $\square$

$I_U$ est situé au-dessus de la coupure : $u_-X=5\cdot10^{-19}X>J=\lfloor10^{-22}X\rfloor$, donc toutes
ses longueurs appartiennent à $Y$ (une condition plus faible comme « $J<X/100$ » ne suffirait pas :
il faut $J<u_-X$). $I_U$ contient au moins $0{,}01\rho X/r-1$ entiers, chacun avec $2/j\ge2/(u_+X)$ :
$\lambda_U\ge2(0{,}01\rho/r-1/X)/u_+\to0{,}04\rho/(1-3{,}98\rho)>4\cdot10^{-14}$, donc
$\lambda_U\ge10^{-14}$ pour $X$ grand, et avec $r!\le r^r=10^{18r}$ :
$$\Lambda_r\ge10^{-14r-18r-6}4^{-r}\ge10^{-33r}.\tag{5.2}$$

### 5.4 La marge

Pour $0<l<h\le1$ et $m\ge1$, posons $S_m(l,h)=\sum_{lX\le j\le hX}\frac2j
\big(\frac jX\big)^m=\frac2X\sum_{lX\le j\le hX}\big(\frac jX\big)^{m-1}$ ; c'est une
somme de Riemann d'une fonction monotone bornée par 1, donc
$|S_m(l,h)-2(h^m-l^m)/m|\le4/X$. Sous $\pi$, $W$ et $Z$ sont des sommes pondérées de
Poisson indépendants : leurs cumulants sont $\kappa_m(W)=S_m(0{,}01;0{,}24)$,
$\kappa_m(Z)=S_m(0{,}01;0{,}16)$, et $\mathrm{Cov}(W,Z)=\kappa_2(Z)$ (les lettres de $Z$
sont celles de $W$ dans la sous-bande, avec le même poids). Les valeurs limites sont
$$\mathbb EW=0{,}46,\ \ \mathbb EZ=0{,}30,\ \ \mathrm{Var}\,W=0{,}0575,\ \
\mathrm{Cov}(W,Z)=\mathrm{Var}\,Z=0{,}0255,\ \ \kappa_3(Z)=0{,}00273,$$
d'où $\mathbb E[WZ]=0{,}138+0{,}0255=0{,}1635$, $\mathbb E[W^2]=0{,}2691$,
$\mathbb E[Z^3]=0{,}00273+3\cdot0{,}0255\cdot0{,}30+0{,}027=0{,}05268$ et
$$\mathbb E\big[(W-0{,}51)Z-0{,}02(W^2+Z^3)\big]=0{,}0105-0{,}0064356=
0{,}0040644=\tfrac{10161}{2500000}.$$
Ces moments sont des polynômes de degré $\le3$ en des $S_m$ de module $\le1$, à
coefficients de somme $\le25$ en module : l'écart à la valeur limite est $\le100/X$.

Compteurs : $\pi(C)=\sum_{J<j<X/2}2/j\le2\log\frac{X}{2J}\le2\log(1/\eta)<102$, et
$\pi(H)=\sum_{j\in\mathcal B_H}2/j\le(\rho X+1)\frac4X=4\rho+4/X$. Donc
$$\pi(f)\ge0{,}0040644-1{,}02\cdot10^{-4}-4\cdot10^{-6}-\frac{100+4\cdot10^6}{X}
\ge0{,}00395 .\tag{5.3}$$
De même $\pi(|f|_+)\le0{,}1635+0{,}153+0{,}0065+0{,}0002+0{,}0001+O(1/X)\le1$.

C'est le seul endroit où la dimension 2 intervient quantitativement : la marge est
positive grâce à la covariance $0{,}0255$ ; en dimension 1, la marge vaut $-0{,}0311$
(§ 12.1).

### 5.5 Densité des poids des sous-listes

Pour $t\ge0$ entier, soit $\beta_t=\sum_{w\text{ porté par }(J,K],\ T(w)=t}b_w=
\pi(\#\{\text{sous-listes de }Y\text{ de poids entier }t\})$.

**Lemme 5.3.** (a) $\sum_t\beta_t=e^{2(h_K-h_J)}\le(2/\eta)^2$. (b) Pour $t\ge1$,
$\beta_t\le\frac{2}{t}\sum_{t'}\beta_{t'}\le\Delta/X$ avec $\Delta:=2(2/\eta)^2/\eta=
8\cdot10^{66}$.

*Preuve.* (a) $\sum_wb_w=\prod_{J<j\le K}e^{2/j}$, et $h_K-h_J\le\log(K/J)\le\log(2/\eta)$.
(b) Pour $T(w)=t\ge1$ : $t\,b_w=\sum_jj\,w_jb_w=\sum_jj\cdot\frac2j\,b_{w-e_j}=
2\sum_{j:w_j\ge1}b_{w-e_j}$. En sommant sur $T(w)=t$, chaque $w'=w-e_j$ est compté au plus
une fois (car $j=t-T(w')$) : $t\beta_t\le2\sum_{t'}\beta_{t'}$. Enfin $t\ge J+1>\eta X$
pour une sous-liste non vide. $\square$

Ainsi le nombre moyen de sous-listes dont le poids normalisé tombe dans un intervalle de
longueur $\ell$ est $\le\Delta(\ell+1/X)$.

### 5.6 Coût des pénalités

- $\pi(R_1)\le(2/\eta)^2/M=4\cdot10^{44}M^{-1}$.
- $R_2$ : la zone près de $1/2$ contient $\le4\alpha X+1$ poids entiers, chacun des
  $n+1$ bords $\le16X/n^2+1$ : $\pi(R_2)\le\Delta\big(4\alpha+\frac{16(n+1)}{n^2}+
  \frac{n+2}{X}\big)$.
- $R_3$ : pour $l,c,t$ fixés et $y_1,\dots,y_{l-1}$ fixés, la condition
  $|\sum c_iy_i-t|\le10/n$ laisse au dernier poids un intervalle de longueur $20/n$
  (car $|c_l|\ge1$), soit $\le20X/n+1$ longueurs. Les moments factoriels de Poisson
  donnent pour un $l$-uplet de longueurs fixées la moyenne $\prod_i2/j_i$, avec
  $2/j_l\le2/(\eta X)$ et $\sum_{J<j\le K}2/j\le2\log(K/J)\le2\log(1/\eta)<102$ (car $K/J\le1/\eta$ pour $X$ grand). Donc
  $$\pi(R_3)\le\sum_{l=1}^{\lceil1/\eta\rceil}2\cdot3^l\cdot102^{l-1}\cdot\frac2\eta
  \Big(\frac{20}n+\frac1X\Big)\le\Delta_3\Big(\frac{20}n+\frac1X\Big),\qquad
  \Delta_3:=10^{3\cdot10^{22}} .$$
  *Variante équivalente* (celle de la formalisation Lean) : compter plutôt les triplets
  non ordonnés $(S_{-1},S_1,S_2)$ de sous-listes deux à deux disjointes, non toutes
  vides, de support visible, avec $t\in\{0,1\}$ et
  $|\sigma(S_1)+2\sigma(S_2)-\sigma(S_{-1})-t|\le10/n$, sans borne sur leur taille.
  Les événements interdits sont les mêmes (lemme 7.4 n'utilise que cela) et le coût se
  borne de la même façon (borne vérifiée en Lean).
- $R_4$ : chaque cellule contient $\le dX/n+1$ poids entiers ; avec $\sigma(m)$ le nombre
  d'indices suspects, $\pi(R_4)\le2\sigma(m)\Delta(1/n+1/X)$, et le § 6 donne
  $\sigma(m)\le2^{-M^3/8}m$.

Avec $M=10^{101r}$, $\alpha=10^{-102r}$, $n\ge2^{M^4}$, $X\ge n^{10}$ :
$10^6\pi(R_1)\le4\cdot10^{50-101r}\le p/4$ ; $10^6\Delta\cdot4\alpha\le p/16$ ;
$10^6\Delta\cdot16(n+1)/n^2\le p/16$ ; $10^6\Delta(n+2)/X\le p/16$ ;
$10^6\pi(R_3)\le p/8$ ; $10^6\pi(R_4)\le p/8$. Donc
$$10^6\,\pi(R)\le p .\tag{5.4}$$

### 5.7 Conclusion du § 5

Par (5.1), le lemme 5.2, (5.3), (P10), (5.2) et (5.4) :
$$e^{2h_J}\frac{\pi(\Phi_v)}{b_v}\ge\Lambda_r\big(0{,}00395-1{,}3\cdot10^{-25}e^{z}\big)-p
\ge0{,}0039\cdot10^{-33r}-p\ge p .\tag{5.5}$$
*Ordre des limites* : le terme positif ne dépend que de la ligne 1 du
tableau ; les pénalités sont multipliées par $3\cdot10^5$ seulement (masque court), pas
par $\Lambda_r$ ; $M,\alpha,n,K$ sont choisis ensuite pour les rendre $\le p$.

---

## 6. Lemme des indices suspects (version effective)

**Définition.** Soient $M\ge2$, $0<\alpha<1/4$, $m$ pair. Un indice entier
$1\le i\le(1/2-\alpha)m$ est *suspect* s'il existe des entiers $d_0,\dots,d_i$ avec
$d_i\ne0$, $\sum_j|d_j|\le M$ et $\sum_{j=0}^id_j\binom mj=0$. ($i=0$ n'est jamais
suspect.) On note $\sigma(m)$ leur nombre. C'est une définition finie : l'ensemble des
indices suspects est déterminé par $(M,\alpha,m)$, donc $R_4$ est un polynôme bien
défini.

**Lemme 6.1 (Descartes).** Si $R\ne0$ est un polynôme réel et $c>0$, le nombre de
changements de signe $V$ de la suite des coefficients vérifie $V((\tau-c)R)\ge V(R)+1$.
En conséquence un polynôme à $l$ coefficients non nuls a au plus $l-1$ racines $>0$
comptées avec multiplicité.

*Preuve.* Lisons les coefficients non nuls de $R$ par degrés croissants ; ils forment
$V(R)+1$ blocs de signes constants $\sigma_0,\dots,\sigma_V$ (alternés). Soit $f_q$ le
premier degré du bloc $q$. Le coefficient de $(\tau-c)R$ en $f_q$ est
$r_{f_q-1}-c\,r_{f_q}$ ; $r_{f_q-1}$ est nul ou du signe $\sigma_{q-1}=-\sigma_q$, et
$-c\,r_{f_q}$ est du signe $-\sigma_q$ : ce coefficient est non nul de signe $-\sigma_q$.
Le coefficient dominant de $(\tau-c)R$ a le signe $\sigma_V$. On lit ainsi $V+2$
coefficients de signes alternés, d'où $\ge V+1$ changements. La conséquence suit par
récurrence sur les racines positives (division exacte). $\square$

**Lemme 6.2 (petites valeurs des polynômes creux).** Soit $A\in\mathbb Z[\tau]$ avec
$A(0)\ne0$ et au plus $M$ coefficients non nuls, $0<\beta<1$ et
$\varepsilon<\beta^{M-1}/M$. Alors $E=\{\tau\in(0,1]:|A(\tau)|\le\varepsilon\}$ est
recouvert par au plus $M-1$ intervalles de longueur $2\beta$.

*Preuve.* Soit $l\le M$ le nombre de monômes $\tau^{e_1},\dots,\tau^{e_l}$ de $A$
($e_1=0$). Si $l=1$, $|A|\ge1>\varepsilon$ et $E=\emptyset$. Supposons $l\ge2$ et
$\tau_1<\dots<\tau_l$ dans $E$ deux à deux distants d'au moins $\beta$. Par le lemme 6.1
un élément non nul de l'espace $\mathcal E=\mathrm{vect}(\tau^{e_1},\dots,\tau^{e_l})$ a
au plus $l-1$ zéros positifs : l'évaluation en $\tau_1,\dots,\tau_l$ est inversible sur
$\mathcal E$, et il existe $L_k\in\mathcal E$ avec $L_k(\tau_q)=\delta_{kq}$. Les $l-1$
points $\tau_q$ ($q\ne k$) sont donc tous les zéros positifs de $L_k$, et
$L_k=\prod_{q\ne k}(\tau-\tau_q)\,R_k$ avec $R_k$ polynôme. Par le lemme 6.1,
$l-1\ge V(L_k)\ge V(R_k)+(l-1)$, donc $V(R_k)=0$ : les coefficients non nuls de $R_k$
ont tous le même signe, d'où $|R_k(0)|\le|R_k(\tau_k)|$. Ainsi
$$|L_k(0)|=\prod_{q\ne k}\tau_q\,|R_k(0)|\le\prod_{q\ne k}\tau_q|R_k(\tau_k)|=
\prod_{q\ne k}\frac{\tau_q}{|\tau_k-\tau_q|}\le\beta^{1-l}.$$
Comme $A=\sum_kA(\tau_k)L_k$, on aurait $1\le|A(0)|\le l\varepsilon\beta^{1-l}<1$.
Donc toute partie $\beta$-séparée de $E$ a au plus $l-1$ points ; une partie maximale
donne le recouvrement. $\square$

**Proposition 6.3.** Soient $q=(1/2-\alpha)/(1/2+\alpha)$, $\beta\in(0,1)$, $H\ge1$ et
$\varepsilon=\beta^{M-1}/(2M)$. Si $\frac{2MH(H+1)}{m}+Mq^{H+1}\le\varepsilon$, alors
$\sigma(m)\le M(2H+3)^M(2\beta m+1)$.

*Preuve.* Soit $i$ suspect et $u=i/(m-i)\in(0,q]$. Posons
$r_l=\binom m{i-l}/\binom mi=\prod_{t=0}^{l-1}\frac{i-t}{m-i+t+1}$ ($0\le l\le i$),
$r_l=0$ pour $l>i$. Chaque facteur est dans $[0,u]$ et
$u-\frac{i-t}{m-i+t+1}=\frac{i(t+1)+t(m-i)}{(m-i)(m-i+t+1)}\le\frac{4(t+1)}m$
(car $m-i\ge m/2$). Par télescopage $|u^l-r_l|\le2l(l+1)/m$, et $r_l\le u^l\le q^l$.
Soit $A(\tau)=\sum_{l\le H}d_{i-l}\tau^l$ ($d_{<0}=0$) : entier, $A(0)=d_i\ne0$, au plus
$M$ coefficients non nuls. En divisant la relation de suspicion par $\binom mi$,
$\sum_ld_{i-l}r_l=0$, d'où
$|A(u)|\le M\max_{l\le H}|u^l-r_l|+Mq^{H+1}\le\varepsilon$. Donc $u\in E_A$. Il y a
au plus $(2H+3)^M$ polynômes $A$ possibles, chaque $E_A$ est couvert par $\le M$
intervalles de longueur $2\beta$ (lemme 6.2), et les $u_i=i/(m-i)$ sont espacés d'au
moins $1/m$, donc chaque intervalle en contient $\le2\beta m+1$. $\square$

**Application.** Prenons $\beta=2^{-M^3/4}$, $H=M^7$. Notre $\alpha=10^{-102r}\ge M^{-2}$,
donc $q\le e^{-4\alpha}$ et $Mq^{H+1}\le Me^{-4M^5}\le\varepsilon/2$ ; pour
$m\ge2^{M^4}$, $2MH(H+1)/m\le4M^{15}2^{-M^4}\le\varepsilon/2$ (rappel
$\varepsilon\ge2^{-M^4/4}/(2M)$). Donc
$$\sigma(m)/m\le M(2M^7+3)^M\big(2^{1-M^3/4}+2^{-M^4}\big)\le2^{-M^3/8}.$$
Cette version effective remplace l'argument par compacité de la note source et rend le
seuil en $n$ explicite.

---

## 7. Plateau et réflexion

Dans les §§ 7–8, on fixe $x$ avec $x_{\le J}=v\in\mathcal V$ et $\Phi_v(x)>0$.
Par le lemme 4.3(c), $G(Y)>R(Y)\ge0$ ; comme $G\le1$ et $R_2,R_3,R_4$ sont entiers :
$$G(Y)>0,\qquad R_2=R_3=R_4=0,\qquad\#\{\text{sous-listes visibles}\}<M. \tag{7.1}$$
On fixe un choix $U$ de $r$ marques (il en existe par le lemme 4.2(c)) ; alors
$W>0{,}51$, $H=0$, $C<10^{12}$ (sur $Y\setminus U$, et $H(Y)=0$).

**Lemme 7.1 (noyau en plateau).** Soient $p_1,p_2$ les deux longueurs de $v$ dans $I$
et $A=p_1p_2\ge(X/n^2)^2$. Le coefficient $N_t$ de $\tau^t$ dans
$(1-\tau)^{-3}(1-\tau^{p_1})(1-\tau^{p_2})=(1-\tau)^{-1}\prod_{q=1}^2
(1+\tau+\dots+\tau^{p_q-1})$ vaut $0$ si $t<0$ et $A$ si $t\ge p_1+p_2-2$ ; en
particulier $N_t=A$ dès que $t/X\ge4/n^2$.

*Preuve.* $N_t$ est la somme des coefficients de degré $\le t$ de $\prod_q(1+\dots+\tau^{p_q-1})$, polynôme à coefficients $\ge0$ de degré $p_1+p_2-2$ et de somme des coefficients $p_1p_2$. Enfin $p_1+p_2\le4X/n^2$. $\square$

**Lemme 7.2 (formule du plateau).** Pour $0\le i\le m$, soit
$P_i=\sum_D(-1)^{|D|}$, la somme portant sur les sous-listes non vides $D$ de $Y$ de poids
dans $\mathcal C_i$. Alors
$$\frac QA=\sum_{i=0}^m(-1)^{m-i}\binom miP_i\in\mathbb Z .\tag{7.2}$$

*Preuve.* En développant,
$Q=\sum_{D\subseteq Y}\sum_{L'\subseteq L(v)}(-1)^{|D|+|L'|}N_{K-T(D)-T(L')}$, où $L(v)$
désigne les $n$ occurrences de $v$ dans $L$. Pour $|L'|=l$,
$T(L')/X\in[ld/n,\ ld/n+l/n^3]$, donc, avec $\sigma=T(D)/X$,
$t/X:=(K-T(D)-T(L'))/X\in[1-a-\sigma-ld/n-1/n^2,\ 1-a-\sigma-ld/n]$.

*$D=\emptyset$* : $t/X\ge1-a-d-1/n^2=a-1/n^2\ge4/n^2$ par (P6), donc $N=A$ pour tout
$L'$ et la contribution est $A\sum_l(-1)^l\binom nl=0$.

*$D$ visible non vide* : toute lettre de $Y$ pèse plus que $\eta=2a$, donc $\sigma>a$ ;
le cas $\sigma=1-a$ est le bord $i=n$, exclu par $R_2=0$ ; ainsi $\sigma\in\mathcal C_i$ pour un $i$, et par $R_2=0$, $\sigma$
est à distance $>8/n^2$ des bords de $\mathcal C_i$. Écrivons
$\sigma=a+(i+\vartheta)d/n$, $0<\vartheta<1$ ; avec $1-a=a+d$,
$1-a-\sigma-ld/n=\frac dn(n-i-l-\vartheta)$. Si $l\le n-1-i$, c'est $\ge\frac dn
(1-\vartheta)>8/n^2$, donc $t/X>7/n^2$ et $N=A$. Si $l\ge n-i$, c'est
$\le-\frac dn\vartheta<-8/n^2$, donc $t<0$ et $N=0$. La contribution est
$(-1)^{|D|}A\sum_{l=0}^{m-i}(-1)^l\binom nl=(-1)^{|D|}A(-1)^{m-i}\binom m{m-i}$
(identité $\sum_{l\le k}(-1)^l\binom nl=(-1)^k\binom{n-1}k$, par récurrence sur $k$ avec Pascal).

*$D$ non visible* ($\sigma>1-a$) : $t<0$ pour tout $L'$, contribution nulle. $\square$

*Remarque.* Le signe du multiplicateur de la cellule $i$ est $(-1)^{m-i}$ ; c'est
l'égalité des signes des cellules $i$ et $m-i$, et non le signe lui-même, qui dépend de la
parité de $n$ ($m$ pair).

**Lemme 7.3 (réflexion).** Si de plus $Q(x)=0$, alors $P_{m-i}=-P_i$ pour tout $i$.

*Preuve.* La symétrie $\sigma\mapsto1-\sigma$ envoie $\mathcal C_i$ sur $\mathcal C_{m-i}$
(au bord près, exclu par $R_2=0$), car $2a+d=1$. La cellule centrale $\mathcal C_{m/2}=
[1/2-d/(2n),1/2+d/(2n))$ est contenue dans $\{|\sigma-1/2|\le2\alpha\}$ par (P4), donc
vide : $P_{m/2}=0$. $m$ étant pair, $(-1)^{m-i}=(-1)^i$ et (7.2) s'écrit
$\sum_{i<m/2}d_i\binom mi=0$ avec $d_i=(-1)^i(P_i+P_{m-i})$. Supposons un $d_i\ne0$ et
soit $i^*$ le plus grand ; $i^*\ge1$, sinon la relation
se réduit à $d_0=0$. Alors $\mathcal C_{i^*}$ ou $\mathcal C_{m-i^*}$ contient une
sous-liste visible non vide, de poids $\sigma$ avec $|\sigma-1/2|>2\alpha$ ($R_2=0$) ;
après réflexion éventuelle, $a+i^*d/n<1/2-2\alpha$, d'où $i^*<(1/2-2\alpha/(1-2a))n\le
(1/2-2\alpha)n\le(1/2-\alpha)m$ par (P4). De plus
$\sum_{j\le i^*}|d_j|\le\#\{\text{sous-listes visibles non vides}\}<M$ par (7.1), et
$\sum_{j\le i^*}d_j\binom mj=0$ : $i^*$ est suspect. Mais alors $R_4\ge1$, contraire à
(7.1). $\square$

**Lemme 7.4 (séparation, conséquence de $R_3=0$).**
(a) Deux sous-listes distinctes de poids $\le1/2-\rho/10$ ont des poids distants de plus
de $10/n$.
(b) Deux sous-listes $D,E$ dont la somme des poids est dans $[1-3/n,1+3/n]$ sont
disjointes.

*Preuve.* (a) Retirer les occurrences communes : $D\setminus E$ (coefficients $+1$) et
$E\setminus D$ ($-1$), non tous deux vides, $t=0$ : $|\sum c_iy_i|=|\sigma_D-\sigma_E|$.
Le support pèse $\le\sigma_D+\sigma_E\le1-\rho/5<1-a$ (P2) et a moins de $1/\eta$
éléments : c'est un uplet compté par $R_3$ si $|\sigma_D-\sigma_E|\le10/n$.
(b) Si $D\cap E\ne\emptyset$, prendre le support $D\cup E$ avec $c=2$ sur $D\cap E$ et
$c=1$ ailleurs, $t=1$ : $|\sum c_iy_i-1|=|\sigma_D+\sigma_E-1|\le3/n$. Le support pèse
$\le\sigma_D+\sigma_E-\eta\le1+3/n-\eta<1-a$ par (P5). Compté par $R_3$. $\square$

Appelons *groupe* toute sous-liste de $Y$ formée de lettres de poids $<1/2$, de poids
total dans $[1-1/n,1+1/n]$, et posons $\mathcal B=[1/2-0{,}7\rho,\ 1/2-0{,}3\rho]$.

**Lemme 7.5 (complément).** Si $Q(x)=0$, toute sous-liste $D$ de poids dans
$\mathcal B$ est contenue dans un groupe.

*Preuve.* $D$ est visible et non vide. Toute sous-liste de la même cellule a un poids à
moins de $d/n<1/n$ de $\sigma_D$, donc $\le1/2-0{,}3\rho+1/n\le1/2-\rho/10$ (P7) : par
7.4(a) $D$ est seule dans sa cellule $\mathcal C_i$, et $P_i=(-1)^{|D|}\ne0$. Par 7.3,
$P_{m-i}\ne0$ : il existe $E$ non vide de poids dans $\mathcal C_{m-i}$. Alors
$\sigma_D+\sigma_E\in[1-d/n,1+d/n)$, donc $D\cap E=\emptyset$ (7.4(b)) et
$\sigma_E\le1+1/n-\sigma_D<1/2+\rho$. Une lettre de $E$ de poids $\ge1/2$ serait dans
$\mathcal B_H$, contraire à $H=0$. Les lettres de $D$ pèsent $<1/2$ aussi. $D\cup E$ est
un groupe. $\square$

(L'hypothèse (P3), $2\alpha<0{,}3\rho$, sert ici : sans elle, la fenêtre $\mathcal B$
pourrait tomber dans la zone exclue par $R_2$ et le lemme 7.5 serait vide.)

---

## 8. Le recouvrement force $Q\neq0$

**Proposition 8.1.** Si $\Phi_v(x)>0$, alors $Q(x)\ne0$, donc $|Q(x)|\ge A\ge(X/n^2)^2$.

*Preuve.* Supposons $Q(x)=0$ ; on garde les notations du § 7.

*(i) Peu de groupes.* Deux groupes distincts $\Gamma\ne\Gamma'$ ont une intersection de
poids $<1/2+\rho/5$ : sinon $\Gamma\setminus\Gamma'$ et $\Gamma'\setminus\Gamma$ sont
distincts, de poids $\le1+1/n-1/2-\rho/5\le1/2-\rho/10$ et distants de $\le2/n$,
contraire à 7.4(a). La trace d'un groupe hors de $U$ pèse au moins
$1-1/n-ru_+=1/2+1{,}99\rho-1/n>1/2+\rho/5$ ; deux groupes de même trace seraient donc
égaux. Les traces sont des parties de l'ensemble des $C<10^{12}$ lettres de poids $<1/2$
de $Y\setminus U$ : il y a au plus $2^{10^{12}}$ groupes.

*(ii) Chaque paire est couverte par un groupe riche en marques.* Soient $x\ne y$ deux
occurrences de $Y\setminus U$ de poids dans $[0{,}01;0{,}24]$, et
$l=\lfloor(1/2-0{,}5\rho-x-y)/u_-\rfloor$ ; comme $x+y\in[0{,}02;0{,}48]$,
$0{,}03r<l<r$. Pour toute partie $\Lambda\subseteq U$ à $l$ éléments,
$\sigma(\Lambda\cup\{x,y\})\in[1/2-0{,}5\rho-u_-,\ 1/2-0{,}5\rho+r(u_+-u_-)]
\subseteq\mathcal B$ par (P1) ($r(u_+-u_-)=0{,}01\rho$). Par le lemme 7.5,
$\Lambda\cup\{x,y\}$ est contenue dans un groupe. Un groupe $\Gamma$ avec
$g=|\Gamma\cap U|\le0{,}995r$ contient au plus
$\binom gl\le(0{,}995)^l\binom rl$ de ces parties. Par (i) et (P9),
$2^{10^{12}}(0{,}995)^{0{,}03r}<1$ : il existe un groupe $\Gamma_{xy}\ni x,y$ avec
$|\Gamma_{xy}\cap U|>0{,}995r$.

*(iii) Unicité.* Si $\Gamma_{xy}$ et $\Gamma_{xy'}$ partagent $x$, leur intersection
contient $x$ et plus de $0{,}99r$ marques, donc pèse plus de
$0{,}01+0{,}99(1/2-2\rho)=0{,}505-1{,}98\rho>1/2+\rho/5$ : ils sont égaux par (i).

*(iv) Contradiction.* $W>0{,}51$ et chaque lettre de la bande pèse $\le0{,}24$, donc la
bande $[0{,}01;0{,}24]$ contient au moins trois lettres. Fixons-en une, $x$ ; pour toutes
les autres $y$, $\Gamma_{xy}=\Gamma$ par (iii). $\Gamma$ contient donc toutes les lettres
de $W$ et plus de $0{,}995r$ marques : il pèse plus de
$0{,}51+0{,}995(1/2-2\rho)=1{,}0075-1{,}99\rho>1+1/n$. Contradiction avec la définition
d'un groupe. Donc $Q\ne0$, et (7.2) donne $|Q|\ge A$. $\square$

---

## 9. Fin de la preuve du théorème A

Posons $c'=(X/n^2)^4$ et
$$P_K=\frac{Q^2-c'\sum_{v\in\mathcal V}\Phi_v}{B^2}.$$

- *Poids* $\le2K$ (lemmes 2.4 et 4.3(a)).
- *Positivité.* En un point $x$, au plus un $v$ (celui avec $x_{\le J}=v$) peut avoir
  $\Phi_v(x)>0$ (lemme 4.3(b)). Si c'est le cas, $\Phi_v(x)\le1$ et $Q(x)^2\ge c'$
  (proposition 8.1), donc $Q^2-c'\Phi_v\ge0$. Sinon $\sum_v\Phi_v(x)\le0$.
- *Valeur au vide* : $P_K(0)=Q(0)^2/B^2=1$ (lemme 4.3(d)).
- *Moyenne.* Par le lemme 2.4 et (5.5),
  $$1-B\pi(P_K)=\frac{c'}{B}\sum_v\pi(\Phi_v)\ge\frac{c'}{B}\,p\,e^{-2h_J}\sum_vb_v,
  \qquad\sum_{v\in\mathcal V}b_v=\frac{\lambda_I^2}{2}\frac{\lambda_L^n}{n!},$$
  avec $\lambda_I=\sum_{j\in I}2/j\ge1$ et $\lambda_L=\sum_{j\in L}2/j\ge1/n^2$
  ($K\ge n^{10}$). Avec $B\le X^2$ et $e^{-2h_J}\ge(eJ)^{-2}\ge(e\eta X)^{-2}$ :
  $$1-B\pi(P_K)\ge p\,\frac{X^4}{n^8}\,\frac1{X^2}\,\frac{1}{e^2\eta^2X^2}\,
  \frac{n^{-2n}}{2\,n!}\ge p\,n^{-3n-8}=c_2 .$$

Par le lemme 2.3, $B\mu(0)\le B\pi(P_K)\le1-c_2$ pour toute loi admissible et tout
$K\ge K_0$. $\square$

**Majoration du gain de cette construction.** Comme $\Phi_v\le\mathbf 1_{x_{\le J}=v}$,
$\sum_v\pi(\Phi_v)\le e^{-2h_J}\sum_vb_v$ ; avec $\lambda_I\le2$, $\lambda_L\le3/n^2$,
on obtient $1-B\pi(P_K)\le10^{46}(3/n^2)^n\le10^{46}n^{-n}$. Le gain de cette construction est donc infime.
Indépendamment de toute construction, il ne peut pas dépasser 11,29 % (§ 12.3).

---

## 10. Passage au crible (théorème B)

On utilise seulement, du § 9 : $P_K$ est de poids $\le2K$, $P_K\ge0$ sur tout
$\mathbb N_0^K$ (hauteurs arbitraires), $P_K(0)=1$, $B\pi(P_K)\le1-c_2$. On écrit
$P_K=\sum_wf_wA_w$ (somme finie). $K$ est fixé ; $z\to\infty$ ensuite.

### 10.1 Découpage

$j_0=\lfloor\sqrt K\rfloor$, $s_0=2\lceil\log K\rceil$ (pair), $D_0=K+(s_0+3)j_0$,
$h=j_0/D_0$, $t_p=\log p/\log z$.

- *Grands premiers* $t_p>K/D_0$ : ignorés.
- *Bandes* $j_0<j\le K$ : premiers avec $t_p\in((j-1)/D_0,j/D_0]$ ; $l_j=\sum\ell_p$
  sur la bande ; $l_j=0$ pour $j\le j_0$. $\lambda_j=2/j$, $\theta_j=\min(1,\lambda_j/l_j)$
  (convention : $\theta_j=1$ si $l_j=0$), $a_j=(\lambda_j-l_j)_+$ (donc $a_j=\lambda_j$
  pour $j\le j_0$), $\Lambda=\sum_{j\le K}\lambda_j=2h_K$.
- *Petits premiers* $t_p\le h$ : blocs $h2^{-i-1}<t_p\le h2^{-i}$, $i\ge0$.

On note $\xi_p\in\{0,1\}$ l'indicatrice « $p$ divise $m$ » (« $p$ présent »). Sous la loi
de référence, les $\xi_p$ sont des Bernoulli indépendantes de paramètres $g(p)$.

### 10.2 Couplage avec la loi de Poisson

Pour chaque premier de bande avec $g(p)>0$ : si $\xi_p=1$, tirer
$N_p\sim\mathrm{Pois}(\ell_p)$ conditionné à $N_p\ge1$ ; si $\xi_p=0$, $N_p=0$. Garder
chaque unité avec probabilité $\theta_{j(p)}$. Sommer par bande, puis ajouter des
$\mathrm{Pois}(a_j)$ indépendants : on obtient $Y'=(Y'_j)_{j\le K}$.

**Lemme 10.1.** Sous la référence, $Y'\sim\pi_K$ exactement.

*Preuve.* $g(p)=1-e^{-\ell_p}$, donc $N_p\sim\mathrm{Pois}(\ell_p)$ ; l'amincissement donne
$\mathrm{Pois}(\theta_j\ell_p)$, la somme de bande $\mathrm{Pois}(\min(l_j,\lambda_j))$,
l'ajout $\mathrm{Pois}(\lambda_j)$ ; tout est indépendant. $\square$

Posons $G_1(\xi)=e^{\sum_ja_j}\,\mathbb E[P_K(Y')\mid\xi]$ (espérance sur l'aléa
auxiliaire).

**Lemme 10.2.** (a) $G_1\ge0$ ; si $\xi_p=0$ pour tout premier de bande, $G_1\ge1$.
(b) $G_1=\sum_Tc_T\prod_{p\in T}\xi_p$ avec $c_T=0$ sauf si $\sum_{p\in T}t_p\le2K/D_0$,
et $|c_T|\le e^{2\Lambda}4^K\sum_w|f_w|=:C_K$ dès que $\ell_p\le\log2$ sur les bandes,
ce qui a lieu pour $\log z\ge B_0D_0/(j_0\log2)$.

*Preuve.* (a) $P_K\ge0$ sur tout $\mathbb N_0^K$ (c'est là que l'absence de borne de
hauteur dans le théorème A est indispensable). Si tout est absent, l'événement « ajouts
tous nuls », de probabilité $e^{-\sum a_j}$, donne $Y'=0$ et $P_K(0)=1$.
(b) Série génératrice des moments binomiaux :
$$\mathbb E\left[\prod_j(1+u_j)^{Y'_j}\,\middle|\,\xi\right]=e^{\sum_ja_ju_j}\prod_p
\Big(1+\xi_p\frac{e^{\theta_{j(p)}\ell_pu_{j(p)}}-1}{g(p)}\Big),$$
car pour $\xi_p=1$, $\mathbb E[(1+\theta u)^{N}\mid N\ge1]=(e^{\ell\theta u}-e^{-\ell})/g$
et $1+\big((e^{\ell\theta u}-e^{-\ell})/g-1\big)=1+(e^{\ell\theta u}-1)/g$. Comme
$\mathbb E[A_w(Y')\mid\xi]=[u^w]$ de cette série, le coefficient de $\prod_{p\in T}\xi_p$
est $e^{\sum a}\sum_wf_w[u^w]\big(e^{\sum a_ju_j}\prod_{p\in T}(e^{\theta\ell_pu_{j(p)}}
-1)/g(p)\big)$. Chaque facteur $e^{\cdots}-1$ commence au degré 1 en $u_{j(p)}$ :
$[u^w]$ est nul si $T$ a plus de $w_j$ premiers dans une bande $j$, d'où
$\sum_{p\in T}t_p\le\sum_jw_jj/D_0=T(w)/D_0\le2K/D_0$ et $|T|\le2K$. Toutes ces séries
ont des coefficients $\ge0$, donc $|[u^w]\cdots|\le$ leur valeur en $u=\mathbf 1$ :
$e^{\sum a}\prod_{p\in T}(e^{\ell_p}-1)/g(p)=e^{\sum a}\prod e^{\ell_p}\le e^{\Lambda}
2^{|T|}$. Enfin la condition (Ω) au singleton ($w=y=p$) donne
$\ell_p\le B_0/\log p\le B_0/(h\log z)$ sur les bandes. $\square$

### 10.3 Petits premiers

Avec $X_i=\sum_{p\in\text{bloc }i}\xi_p$ et $U_i=\sum_{l\le s_0+2i}(-1)^l\binom{X_i}{l}$,
posons $\Theta=G_1\prod_iU_i$.

- $U_i\ge\mathbf 1_{X_i=0}$ et $U_i\ge0$ ($s_0+2i$ pair) ; donc $\Theta\ge0$ partout
  et $\Theta\ge1$ quand aucun premier $\le z^{K/D_0}$ n'est présent, en particulier
  pour $m$ premier à $P(z)$.
- Les ensembles de premiers des blocs et des bandes sont disjoints : le coefficient de
  $\prod_{p\in T}\xi_p$ dans $\Theta$ est un produit de coefficients, de module
  $\le C_K$ (ceux des $U_i$ valent $0$ ou $\pm1$).
- *Niveau* : $\sum_{p\in T}t_p\le2K/D_0+\sum_i(s_0+2i)h2^{-i}=
  (2K+(2s_0+4)j_0)/D_0=2-2j_0/D_0<2$.

On pose $\lambda_d$ = coefficient de $\prod_{p\mid d}\xi_p$ dans $\Theta$. Alors
$\sum_{d\mid m}\lambda_d=\Theta(\xi(m))\ge\mathbf 1_{(m,P(z))=1}$, et
$$S(z)\le\sum_ma_m\Theta(\xi(m))=\sum_d\lambda_dA_d\le X_0\,\mathbb E_g\Theta+C_K
\sum_{d\mid P(z),\ d\le z^2}|r_d| ,$$
avec $\mathbb E_g\Theta=\sum_d\lambda_dg(d)$, l'espérance sous les Bernoulli
indépendantes.

### 10.4 Le terme principal

Par indépendance et le lemme 10.1,
$\mathbb E_g\Theta=\prod_i\mathbb E_gU_i\cdot e^{\sum a_j}\pi(P_K)$, et
$V(z)=\prod_iV_i\cdot e^{-\sum_jl_j}\cdot e^{-\ell_*}$ avec
$V_i=\mathbb P(X_i=0)$, $\ell_*=\sum_{t_p>K/D_0}\ell_p$. Comme
$a_j+l_j=\lambda_j+(l_j-\lambda_j)_+$,
$$\frac{\mathbb E_g\Theta}{V(z)}=\prod_i\frac{\mathbb E_gU_i}{V_i}\cdot e^{2h_K}\pi(P_K)
\cdot\exp\Big(\ell_*+\sum_{j>j_0}(l_j-\lambda_j)_+\Big).\tag{10.1}$$

- *Blocs.* $\mathbb E_gU_i-V_i\le\mathbb E\binom{X_i}{s_i}\le c_i^{s_i}/s_i!$ (c'est la fonction symétrique élémentaire $e_{s_i}$ des $g(p)$, $\le(\sum g(p))^{s_i}/s_i!$, et $g(p)\le\ell_p$) avec
  $c_i=\sum_{\text{bloc}}\ell_p\le2\log2+B_0/\log2=:c$ (Ω, rapport des logarithmes
  $\le2$, borne inférieure tronquée à 2). Donc
  $\prod_i\mathbb E_gU_i/V_i\le\exp\big(\sum_ie^cc^{s_0+2i}/(s_0+2i)!\big)=1+o_K(1)$,
  uniformément en $z$.
- *Grands premiers.* (Ω) avec $w=z^{K/D_0}$, $y=z$ :
  $\ell_*\le2\log(D_0/K)+B_0D_0/(K\log z)$.
- *Excès de bande.* (Ω) sur la bande $j$ : $l_j\le2\log\frac j{j-1}+\frac{B_0D_0}
  {(j-1)\log z}$ ; avec $\log\frac j{j-1}-\frac1j\le\frac1{j-1}-\frac1j$ :
  $\sum_{j>j_0}(l_j-\lambda_j)_+\le\frac2{j_0}+\frac{B_0D_0h_K}{\log z}$.

**Conclusion.** Avec $B\pi(P_K)\le1-c_2$ :
$$\frac{\mathbb E_g\Theta}{V(z)}\le(1+o_K(1))\,\frac{e^{2h_K}}{B}\,(1-c_2)\,
\exp\Big(2\log\frac{D_0}K+\frac2{j_0}\Big)\exp\Big(\frac{B_0D_0(1+h_K)}{\log z}\Big).$$
Quand $K\to\infty$ : $e^{2h_K}/B\to2e^{2\gamma}$, $D_0/K\to1$, $j_0\to\infty$. Soit
$D>(1-c_2)2e^{2\gamma}$. On choisit d'abord $K\ge K_0$ (dépendant de $D$ et de $B_0$, car $o_K(1)$ dépend de $c$) tel que les trois premiers
facteurs donnent $<D(1-\delta)$ pour un $\delta>0$, puis $z_0(B_0)$ tel que le dernier
soit $<1/(1-\delta)$ et que $\log z\ge B_0D_0/(j_0\log2)$. Pour $z\ge z_0$ :
$S(z)\le DX_0V(z)+C_K\sum_{d\le z^2}|r_d|$, avec $C_K$ indépendant de $z$ (il dépend de $D$ et de $B_0$, à travers le choix de $K$, ce que la définition du § 1.1 permet).
D'où $F_2(2)\le D$, puis $F_2(2)\le(1-c_2)2e^{2\gamma}$. $\square$

*Écarts avec la vérification en Lean* (sans effet sur l'énoncé) :
(1) Lean n'utilise pas le couplage de Poisson exact du lemme 10.1, mais un couplage fini
(chaque premier présent compte 1 avec probabilité $\theta_j$, plus $N$ Bernoulli de
paramètre $a_j/N$ par bande), l'écart à Poisson étant contrôlé puis $N\to\infty$ ; le
lemme 10.1 tel qu'écrit n'est donc pas certifié par la machine (il a été relu à la main).
(2) Lean choisit $j_0$ et $s_0$ d'abord, puis $K$, puis $z_0$, au lieu de
$j_0=\lfloor\sqrt K\rfloor$, $s_0=2\lceil\log K\rceil$ ; l'ordre « $K$ avant $z$ » est respecté.
(3) La condition $\ell_p\le\log2$ du lemme 10.2(b) n'y sert pas (borne des coefficients
indépendante de $z$ sans elle).
(4) $P_K=(Q^2-c'\sum_v\Phi_v)/B^2$ y est construit explicitement à partir du correcteur du
théorème A, au lieu d'être « admis du § 9 » : c'est le même polynôme.

---

## 11. Conséquences

**Corollaire C (jumeaux).** Prenons $a_m=\mathbf 1$ pour $m=b(b+2)$, $1\le b\le x$,
$X_0=x$, $g(2)=1/2$, $g(p)=2/p$ ($p>2$). Le théorème chinois donne
$|r_d|\le2^{\omega(d)}\le\tau(d)$ ; la formule de Mertens donne (Ω) avec $\kappa=2$ et
$V(z)\sim\mathfrak S_2e^{-2\gamma}/\log^2z$, $\mathfrak S_2=2\prod_{p>2}(1-(p-1)^{-2})$.
Avec $z=\sqrt x/\log^3x$, $\sum_{d\le z^2}\tau(d)=O(x/\log^5x)$, et tout premier $p>z$ avec $p+2$ premier
donne un $m=p(p+2)$ premier à $P(z)$ ; les premiers $p\le z$ coûtent au plus $z$. D'où
$\limsup_x\#\{p\le x:\,p+2\text{ premier}\}\big/\big(\mathfrak S_2x/\log^2x\big)\le
4e^{-2\gamma}F_2(2)\le8(1-c_2)$. (Ce corollaire importe Mertens sans le redémontrer.)

**$k$-uplets au niveau $x^\theta$.** Même argument avec $z=x^{\theta/2}$ : la constante de
Selberg $2^\kappa\kappa!\,\theta^{-\kappa}$ (ici $\kappa=2$) est multipliée par
$1-c_2$. Le résultat ne dit rien de plus sur les vrais premiers jumeaux : les meilleures
bornes connues ($\approx3{,}30$, Lichtman 2025) utilisent une information arithmétique
supplémentaire et sont très en dessous de $8(1-c_2)$.

---

## 12. Contrôles

### 12.1 Dimension 1

En dimension 1, Selberg est optimal : $F_1(2)=e^\gamma$ (crible linéaire,
Jurkat–Richert ; exemple de parité de Selberg). Les §§ 2, 4, 6–10 valent sans changement
pour $\kappa=1$ (le plateau utilise une seule petite lettre :
$(1-\tau)^{-2}(1-\tau^{p_1})=(1-\tau)^{-1}(1+\dots+\tau^{p_1-1})$, $A=p_1$) ; $\kappa$
n'y entre que par des constantes. Le seul pas où la dimension compte est la marge du
§ 5.4. Si un sélecteur de cette architecture avait une moyenne positive à $\kappa=1$,
on prouverait $F_1(2)<e^\gamma$, ce qui est faux. On montre qu'aucun n'en a.

**Fait classique (Watterson 1974 ; Arratia–Barbour–Tavaré).** Si $C_j$ est le nombre de
cycles de longueur $j$ d'une permutation uniforme de $N$ éléments, alors
$\mathbb E\prod_j(C_j)_{w_j}=\prod_j(1/j)^{w_j}$ exactement dès que
$\sum_jjw_j\le N$. (Preuve en une ligne : $\prod_j(C_j)_{w_j}$ compte les familles
ordonnées de cycles disjoints de longueurs prescrites, et la probabilité qu'une famille
donnée de cycles de longueur totale $t\le N$ apparaisse est $(N-t)!/N!$.)

**Proposition 12.1.** Pour $\kappa=1$, et pour toute fonction $f$ de $Y$ avec
$\{f>0\}\subseteq\{W>0{,}51\}$ telle que $G$ (défini au § 4.3 avec ce $f$) soit de poids
$\le(1-0{,}99\rho)X$, on a $\pi(G)\le0$.

*Preuve.* Soit $N=\lfloor(1-0{,}99\rho)X\rfloor\le K$ et $\mu_N$ la loi des comptes de
cycles d'une permutation uniforme de $N$ éléments, vue sur $\mathbb N_0^K$. Par le fait
classique, $\mu_N(A_w)=b_w$ (avec $b_w$ de paramètres $1/j$) pour $T(w)\le N$ ; comme $G$
est de poids $\le N$ (poids entiers), $\pi(G)=\mu_N(G)$. Sous $\mu_N$, la longueur totale
vaut $N$. Or $G(Y)>0$ exige au moins $r$ occurrences dans $I_U$ (longueur
$\ge(1/2-2\rho)X$) et $W>0{,}51$ sur la bande disjointe $\mathcal B_W$ : longueur
$>(1{,}01-2\rho)X>N$. Donc $G\le0$ $\mu_N$-presque sûrement, et $\pi(G)\le0$. $\square$

Ainsi, en dimension 1, le gain du § 5.7 disparaît pour tout choix du sélecteur, pas
seulement pour le nôtre (dont la marge vaut d'ailleurs $-0{,}0311$, contre
$+0{,}0040644$ en dimension 2 et $+0{,}1051$ en dimension 3). En dimension 2,
l'analogue naturel (loi d'Ewens de paramètre 2) ne reproduit pas les moments de
$\mathrm{Pois}(2/j)$, et rien n'empêche une marge positive ; le § 5.4 en calcule une. C'est le sens exact de la phrase « en dimension 2, les moments bas
forcent avec probabilité positive une somme de petites longueurs au-dessus de $1/2$ ».
Ce contrôle prouve la cohérence de la méthode avec un théorème connu ; il ne prouve pas
qu'elle est juste en dimension 2.

### 12.2 Parité

- L'inégalité $\Theta(\xi)\ge\mathbf 1_{\xi=0}$ du § 10 est ponctuelle : elle vaut
  pour toute suite, y compris une suite de parité (entiers à nombre pair de facteurs
  premiers). Une telle suite ne peut pas la mettre en défaut ; si sa densité vraie est
  nulle, la borne supérieure est simplement lâche ; si ses restes sont grands, le terme
  $C_K\sum|r_d|$ les absorbe.
- Le vrai danger serait une suite à restes petits dont la densité dépasse
  $(1-c_2)S_2$ : elle réfuterait le théorème B. Les exemples connus (copies
  indépendantes de la parité, Selberg 1950 note 6 et Montgomery–Vaughan ; nos
  constructions) donnent au plus 88,71 % de $S_2$ (§ 12.3). Compatible, puisque
  $c_2\approx10^{-10^{10^{10^{20{,}6}}}}$.
- Le contrôle principal est la dimension 1, où l'exemple de parité de Selberg atteint
  $e^\gamma$ : la proposition 12.1 montre que la méthode y échoue nécessairement.

### 12.3 Compatibilité avec le minorant certifié 88,71 %

Nous disposons d'un minorant certifié par calcul dans le modèle harmonique (non publié)
$F_2(2)\ge5{,}628104526=0{,}8871\,S_2$ (le transfert de ce record du modèle vers le
crible n'a pas été relu séparément). Le théorème B n'est compatible qu'avec
$c_2\le0{,}1129$. La construction donne au plus $c_2\le10^{46}n^{-n}$ (§ 9) : aucune
tension. Le plancher de parité ($S_2/2$) est aussi respecté.

### 12.4 Compatibilité avec les certificats de petite taille

Nous avons certifié que Λ² est exactement optimal dans le modèle harmonique fini pour
$\kappa=2,3$ et $K\le12$, et a trouvé des lois « parfaites » ($B\mu(0)=1$) jusqu'à
$K=13$. Le théorème A dit seulement qu'il n'en existe plus pour $K\ge K_0=n^{10}$, une
taille qu'aucun calcul n'atteindra. Pas de contradiction ; ces certificats ne doivent pas
être lus comme une tendance.

### 12.5 Ce qui a été recalculé

Marge $10161/2500000$ en fractions (trois relectures et ce document) ; Monte-Carlo
$0{,}00410\pm0{,}00004$ ; $\pi(Q^2)=B$ exact ($\kappa=2,3,4$, $K\le7$) ; identité du
plateau (7.2) contre un calcul direct de $Q$ : 312 + 249 configurations, 0 écart (hors
bords ; avec $n$ trop petit, échecs attendus car (P6) est violée) ; encadrements de
Bonferroni sur $2\cdot10^5$ tirages ; couplage du § 10 exact à $3\cdot10^{-51}$ ;
toutes les inégalités (P1)–(P11) ; le lemme 6.2 testé sur 3 000 polynômes creux
aléatoires ($\max|L_k(0)|\beta^{l-1}=1{,}000$, borne atteinte, jamais dépassée).
Ne sont pas reproductibles par calcul : le recouvrement aux tailles réelles ($r=10^{18}$) et
toute la partie asymptotique ; ils sont vérifiés comme suites d'inégalités écrites.

---

## 13. Ce que le résultat ne dit pas

1. Le gain est infinitésimal : $c_2=10^{-10^{20}}n^{-3n-8}$ avec $n\ge2^{M^4}$,
   $M=10^{1{,}01\cdot10^{20}}$, soit $c_2\approx10^{-10^{10^{10^{20{,}6}}}}$ (tour de
   quatre 10) ; et cette construction ne peut pas faire mieux que $10^{46}n^{-n}$, du même
   ordre de tour. Aucun comptage réel n'en est changé.
2. Pas la valeur optimale : on ne sait pas ce que vaut $F_2(2)$ ; seulement
   $0{,}8871\,S_2\le F_2(2)<S_2$.
3. Pas les ensembles extrémaux : rien sur la forme des suites (ou des lois) qui
   approchent $F_2(2)$, ni sur le crible optimal (question 7 de Maynard, ouverte).
4. Pas un gain uniforme en la dimension ni exponentiel : la note source montre que
   la racine $\kappa$-ième du rapport central tend vers 1 (Selberg reste optimal « à
   l'échelle exponentielle ») ; ce point n'est pas repris ici.
5. Pas de seuil effectif raisonnable : $K_0=n^{10}$, et $C_K$ (le multiplicateur des
   restes) est gigantesque.
6. Pas d'autre $s$ : seulement $s=2$ ; et seulement la convention du § 1 (l'extension
   à la convention de Selberg–Brady n'est pas rédigée).
7. Pas de résultat sur les vrais premiers jumeaux au-delà de la borne « crible seul ».
8. « Mieux que Selberg » a un sens précis : mieux que le Λ² de Selberg de niveau $z^2$
   et que la constante $2e^{2\gamma}$ qu'il fournit sur la classe de Li (annexe A). Le
   résultat ne compare pas notre crible aux variantes « Λ² × Bonferroni » à paramètres
   fixés, dont il est lui-même un cas.

---

## 14. Historique des corrections

| source | point | où |
|---|---|---|
| seconde relecture à l'aveugle | écrire $2\alpha<0{,}3\rho$ | (P3), remarque après 7.5 |
| seconde relecture, audit de ChatGPT | $n$ explicite (conditions (P4)–(P8)) | (P4)–(P8), § 3 ; $n\ge2^{M^4}$ |
| relecture du cœur | signe $(-1)^{m-i}$ ; seule l'égalité des signes réfléchis dépend de $n$ impair | après 7.2 |
| relecture du cœur, audit de ChatGPT | fermeture de l'ensemble des limites (indices suspects) | remplacé par la version effective, § 6 |
| relecture du cœur | $\rho\ne r^{-1/2}$, $\eta\ne r^{-2}$ dans la version dim 2 | § 3 (valeurs numériques seules) |
| relecture du cœur et à l'aveugle | rédiger densité des poids, coût de la pénalité 3, convergence | §§ 5.4–5.6 |
| relecture du passage au crible | six oublis : facteurs de (10.1), seuil en $\log z$, convention $\theta_j=1$, positivité de $P_K$ seule utilisée, $\Theta\ge0$, ordre « $K$ avant $z$ » | § 10 |
| audit de ChatGPT | produit décalé nul si $x\not\ge v$ | lemme 2.2(b), 4.3(b) |
| relecture à l'aveugle de ce document | $2\log(2/\eta)=102{,}7$ : borne corrigée en $2\log(1/\eta)<102$ | § 5.6, $R_3$ |
| idem | $\sigma>a$ et bord $i=n$ ; $C_K$ dépend de $B_0$ ; premiers $p\le z$ (jumeaux) | §§ 7.2, 10.4, 11 |
| idem | quatre pas classiques écrits en une ligne | lemme 7.1, § 7.2, § 10.4 |
| idem | contrôle de dimension 1 complet (propriété de Watterson) | proposition 12.1 |
| idem | sens utile de la convention Selberg–Brady | § 1.4 |
| audit de la formalisation Lean | $I_U$ au-dessus de $J$ (il faut $J<u_-X$, pas seulement $J<X/100$) | § 5.3 |
| idem | variante de $R_3$ en triplets non ordonnés (version Lean) | § 5.6 |
| audit de la formalisation du théorème B | quatre écarts machine/texte (couplage fini, ordre $j_0,s_0,K$, $\ell_p\le\log2$ inutile, $P_K$ explicite), sans effet sur l'énoncé | fin du § 10 |
| idem, comparaison aux sources | définitions conformes à Li (source) et à Ford ((g), (r), (Ω)) ; Ford ne définit pas $F_\kappa$ | § 1.1, § 16 |
| constante de Selberg dans la convention de Li | $2e^{2\gamma}$ démontrée (deux sens), nuance « Λ² pur, pas les variantes Λ² × Bonferroni » | § 1.1, annexe A |

---

## 15. Antériorité et sources

Aucun antécédent n'a été trouvé dans le périmètre consulté : aucun texte lu ne donne
$F_\kappa(2)<e^{\kappa\gamma}\Gamma(\kappa+1)$ pour un $\kappa$ entier $\ge2$, et aucun
ne démontre le contraire.

- Selberg [Se, p. 292] évoque le facteur huit obtenu pour les nombres premiers jumeaux et conjecture que cette borne pourrait être optimale. Le théorème B concerne le cadre abstrait du § 1. Le lien avec la remarque historique de Selberg dépend de l’interprétation du problème et des hypothèses admises sur les restes.
- Maynard [Ma, § 3.1, question 7, p. 248–249] demande les fonctions optimales et la structure des ensembles extrémaux. Le théorème B écarte une valeur candidate dans le cadre du § 1. Les deux questions générales restent ouvertes.
- Brady [Br, p. 9] envisage dès 2017 de battre le crible de Selberg au niveau 2 par itération. Il présente aussi le modèle de Poisson et un transfert attribué à Selberg [BP, th. 5, p. 8], avec des hypothèses ponctuelles sur les restes. Le § 10 établit le passage au crible sous les hypothèses du § 1.
- Li [Li] : définition de $F_\kappa$ utilisée (§ 1).
- Graham–Montgomery (Oberwolfach Report 14/2008) : dans le modèle réduit à deux
  largeurs, l'optimum coïncide avec Selberg pour $\kappa$ entier. Modèle réduit : pas de
  contradiction.
- Non consultés, faute d'accès : Selberg, *Lectures on Sieves* (Collected Papers II, §§ 13–14, seul
  endroit plausible où Selberg aurait discuté ce point) ; *Opera de Cribro* ;
  Halberstam–Richert ; MathSciNet et zbMATH.

**Références.**
[Se] A. Selberg, The general sieve-method and its place in prime number theory, Proc. ICM 1950, vol. 1, p. 286–292.
[Ma] J. Maynard, Counting primes, Proc. ICM 2022, vol. 1, p. 240–268, § 3.1, question 7.
[Br] Z. E. Brady, Sieves and Iteration Rules, thèse, Stanford University, 2017.
[BP] Z. Brady, Poisson Imitators and Sieve Theory, th. 5, p. 8.
[Li] H. Li, *Optimal sieve bounds and the parity problem in the critical range*,
version 1, identifiant hexagonmath.org 2612.06030v1 (https://hexagonmath.org/pdf/2612.06030v1),
p. 1–2 (définition de $F_\kappa$, condition (1)) et lemme 6.2 p. 25 ; PDF archivé. Ce n'est pas un identifiant arXiv : le numéro arXiv 2612.06030 désigne un autre
article, sans rapport.
[FI] J. Friedlander, H. Iwaniec, *Selberg's sieve of irregular density*, arXiv 2206.03479,
(1.6)–(1.13) p. 2 (asymptotique de $J$ renvoyée à *Opera de Cribro* § 7.9, densité bilatérale).
[BL] M. Bordignon, E. S. Lee, arXiv 2211.11012, § 2 (versions explicites de
Halberstam–Richert ch. 5, densité bilatérale, constante $e^{\kappa\gamma}\Gamma(\kappa+1)$).
Non ouverts : Halberstam–Richert (1974), *Opera de Cribro*, Diamond–Halberstam (2008).
[Fo] K. Ford, *Sieve methods*, notes de cours, printemps 2023 : (g), (r) p. 4–5, (Ω) p. 18,
définition 2 p. 37, théorème 4.1 p. 45, théorème 4.4 p. 47.
[JR] W. B. Jurkat, H.-E. Richert, *An improvement of Selberg's sieve method I*, Acta
Arith. 11 (1965).
[PS] G. Pólya, G. Szegő, *Problems and Theorems in Analysis II*, partie V (règle de
Descartes).

---

## 16. Usage des IA, statut, auteur

- *Preuve* : proposée par ChatGPT, notes
  « Selberg_compteur_N », « Ordre_3_2_N » et « Selberg_D2_Energie_recouvrement » du
  28 décembre 2026.
- *Relectures adverses* : trois, par Claude (Anthropic) : cœur harmonique (avis
  arrêté avant lecture de l'audit de ChatGPT), seconde relecture à l'aveugle (sans voir la
  première), passage au crible. Aucune n'a relevé d'erreur bloquante ; les lacunes de rédaction signalées sont
  corrigées. Une quatrième relecture, à l'aveugle, de ce document n'a pas non plus relevé
  d'erreur bloquante ; ses corrections figurent au § 14, dont l'argument de Watterson du § 12.1.
- *Rédaction* : Claude, à partir des notes de ChatGPT et des trois rapports ; Claude a
  réécrit et vérifié chaque pas ; deux parties sont nouvelles par rapport à la note
  source : la rédaction complète du § 5 (densité des poids, coût de chaque pénalité) et
  le § 6 sous forme effective, qui rend $n$ et $K_0$ explicites.
- *Formalisation.* Les journaux Lean du 28 décembre 2026 ne signalent que les trois axiomes usuels pour les preuves finales A et B. Deux énoncés initiaux utilisent `sorry`. La preuve A (`Fermeture.selberg_N_dim2`, 34 fichiers) a fait l’objet d’un contrôle indépendant (recompilation de zéro, énoncé identique à l'énoncé posé, non-vacuité : la loi de Poisson produit est admissible pour tout $K$). La constante obtenue en Lean, $10^{-33r}/(32000\,\eta^2n^{2n+8}n!)$, est $\ge c_2$. Le théorème B est vérifié en Lean 4 (`CribleB.theoreme_B_final`, 47 fichiers en tout, mêmes trois axiomes standard) et audité indépendamment, avec conclusion positive. L'audit (une IA, pas un humain) a comparé nos définitions Lean au texte source de H. Li (PDF archivé, $F_\kappa$ p. 1–2 et condition (1)) et de Ford ((g), (r), (Ω)) : conformes ; Ford ne définit pas $F_\kappa$, notre $F_\kappa$ est celui de Li. La phrase « le crible de Selberg donne $2e^{2\gamma}$ dans cette convention » n'est écrite ni chez Li ni chez Ford ; elle est démontrée à l'annexe A. Deux maillons de plus sont en Lean : `FormeSelberg.selberg_ge` (la forme quadratique de Selberg est $\ge1/\sum h$, cœur du sens « Λ² ne fait pas mieux ») et `CribleB.selberg_atteint` / `CribleB.Fsieve_le_selberg` ($F_2(2)\le2e^{2\gamma}$ dans les définitions Lean de Li) ; les parties poissoniennes (lemmes 1.3 à 1.5 de l'annexe A, couplages) et Mertens restent sur papier. Sources non ouvertes : Halberstam–Richert, *Opera de Cribro*. Le corollaire C (jumeaux) n'est pas en Lean. La vérification repose sur le noyau de Lean 4.38.0-rc2 et sur Mathlib (aucun second vérificateur indépendant).
- *Statut* : preuve proposée, relue par des IA, non lue par un mathématicien. Les
  relecteurs ne sont pas indépendants de l'outil (même famille d'IA pour les relectures,
  une IA pour la preuve) ; une lecture experte humaine reste nécessaire.
- *Auteur* : Abraham Brakha, seul. Une IA ne pouvant pas être autrice d'un article, l'auteur signe et porte le texte ; les contributions des IA sont décrites ci-dessus et dans la déclaration de la première page.

---

## Annexe A. La constante du crible de Selberg dans la convention de H. Li

*Numérotation propre à l'annexe (lemmes 1.x, théorèmes 1–2, proposition 3). Les chemins `scripts/` et `lean-selberg/` des §§ A.4–A.5 désignent les fichiers de calcul et de formalisation qui accompagnent ce texte.*

Statut de chaque énoncé : **[P]** prouvé ici en entier ; **[C]** classique, cité ;
**[N]** contrôle numérique (n'entre pas dans les preuves).

### A.0 Cadre et énoncés

**Cadre (H. Li, hexagon 2612.06030v1, p. 1–2 ; Ford, notes 2023, p. 4, 5, 18).** Une
*donnée* est $(a,g,X_0)$ : $a=(a_m)_{m\ge1}$ réels $\ge0$ à support fini, $X_0>0$, $g$
multiplicative avec $g(1)=1$, $0\le g(p)<1$. Pour $z\ge2$ : $P(z)=\prod_{p\le z}p$,
$S(z)=\sum_{(m,P(z))=1}a_m$, $A_d=\sum_{d\mid m}a_m=X_0g(d)+r_d$ ($d\mid P(z)$),
$V(z)=\prod_{p\le z}(1-g(p))$, $\ell_p=-\log(1-g(p))$, $h(p)=g(p)/(1-g(p))$, $h$
multiplicative sur les sans-facteur-carré. Condition de dimension $\kappa>0$, constante $B_0>0$ :
$$\sum_{w\le p\le y}\ell_p\le\kappa\log\frac{\log y}{\log w}+\frac{B_0}{\log w}\qquad(2\le w\le y\le z).\tag{Ω}$$
$F_\kappa(s)$ est la borne inférieure des $D$ qui *conviennent* : pour tout $B_0>0$ il
existe $C,z_0$ (dépendant de $D,\kappa,s,B_0$) tels que pour tout $z\ge z_0$ et toute
donnée vérifiant (Ω),
$S(z)\le DX_0V(z)+C\sum_{d\mid P(z),\,d\le z^s}|r_d|$.

On note $\gamma$ la constante d'Euler et
$$c_\kappa:=\frac{e^{-\kappa\gamma}}{\Gamma(\kappa+1)},\qquad S_\kappa:=\frac1{c_\kappa}=e^{\kappa\gamma}\Gamma(\kappa+1)\qquad(S_2=2e^{2\gamma}).$$

**Crible Λ² de Selberg de niveau $z^2$.** Des réels $(\lambda_d)_{d\mid P(z)}$ avec
$\lambda_1=1$ et $\lambda_d=0$ pour $d>z$. Comme $(\sum_{d\mid m}\lambda_d)^2\ge
\mathbf 1_{(m,P(z))=1}$,
$$S(z)\le M(\lambda):=\sum_ma_m\Big(\sum_{d\mid (m,P(z))}\lambda_d\Big)^2=X_0\,G(\lambda)+\sum_{d\mid P(z)}\rho_d\,r_d,\tag{0.1}$$
$$G(\lambda)=\sum_{d_1,d_2}\lambda_{d_1}\lambda_{d_2}\,g([d_1,d_2]),\qquad \rho_d=\sum_{[d_1,d_2]=d}\lambda_{d_1}\lambda_{d_2}.$$
($M(\lambda)$ est ce que le Λ² *certifie* ; $X_0G(\lambda)$ est son terme principal.)

**Théorème 1 (Λ² ne fait pas mieux que $S_\kappa$) [P].** Soit $\kappa>0$. Il existe
$B_0=B_0(\kappa)$ et, pour chaque $z\ge2$, une donnée $\mathcal D_z$ vérifiant (Ω), avec
$r_d=0$ pour *tout* $d\mid P(z)$, telle que, pour tout crible Λ² de niveau $z^2$,
$$M(\lambda)=X_0G(\lambda)\ \ge\ \frac{X_0V(z)}{\mathbb P(N_z\le z)},\qquad\mathbb P(N_z\le z)\xrightarrow[z\to\infty]{}c_\kappa .$$
Donc $M(\lambda)\ge(S_\kappa-o(1))\,X_0V(z)$, où $o(1)$ ne dépend pas de $\lambda$. Pour
$D<S_\kappa$ et $z$ assez grand, aucun majorant Λ² de niveau $z^2$ ne certifie
$S(z)\le DX_0V(z)+C\sum|r_d|$ sur $\mathcal D_z$ (le reste y est nul et le terme
principal dépasse $DX_0V(z)$).

**Théorème 2 (Selberg atteint $S_\kappa$ dans la convention de Li) [P].** Pour tout
$\kappa>0$, $F_\kappa(2)\le S_\kappa$. Plus précisément, pour tout $D>S_\kappa$ il existe
un crible de la forme « Λ² sur les premiers $>z^h$, Bonferroni sur les premiers $\le z^h$ »
($h=h(D,\kappa,B_0)>0$) qui donne $S(z)\le DX_0V(z)+3^{2/h}\sum_{d\mid P(z),d\le z^2}|r_d|$
pour $z\ge z_0(D,\kappa,B_0)$ et toute donnée vérifiant (Ω).

**Proposition 3 (valeur du terme principal du Λ² sur la classe de Li) [P].** Pour $B_0>0$
et $z\ge2$, soit $\Sigma_\kappa(z,B_0)=\sup_g\inf_\lambda G(\lambda)/V(z)$, le sup portant sur les
$g$ vérifiant (Ω) et l'inf sur les Λ² de niveau $z^2$. Alors
$\limsup_z\Sigma_\kappa(z,B_0)\le S_\kappa$ pour tout $B_0$, et $\liminf_z\Sigma_\kappa(z,B_0)\ge S_\kappa$
dès que $B_0\ge B_0(\kappa)$. *Preuve.* Après suppression des $p$ avec $g(p)=0$ (qui ne
changent ni $G$ ni $V$), le lemme 1.2 (a) et (b) avec $\mathcal S=\{n\mid P(z):n\le z\}$ donne
$\inf_\lambda G=1/J(z)$, et $J(z)V(z)=\mathbb P(X_z\le1)$ (lemme 1.1). Le lemme 1.4 ($u=1$)
donne la première inégalité, uniformément en $g$ ; la donnée du théorème 1, la seconde. $\square$

**Corollaire 4 (lecture de « mieux que Selberg »).** Appelons *constante de Selberg* dans
la convention de Li la valeur limite du terme principal du Λ² de Selberg (tel que Selberg
le définit : $\lambda_d$ portés par $d\le\sqrt{D}=z$) sur la classe (Ω) :
c'est exactement $S_\kappa$ (proposition 3), soit $2e^{2\gamma}$ pour $\kappa=2$.
(i) Le Λ² pur a des restes pondérés par $\rho_d$, $|\rho_d|\le3^{\omega(d)}$, non bornés : il
n'entre pas tel quel dans la définition de $F_\kappa$. Le théorème 2 montre que la même
constante $S_\kappa$ est atteinte au sens strict de Li par une variante admissible
(Λ² sur les premiers $>z^h$, Bonferroni en dessous) : $F_\kappa(2)\le S_\kappa$.
(ii) Avec le théorème B (§ 10), $F_2(2)\le(1-c_2)\,2e^{2\gamma}$ :
la borne optimale est strictement sous la constante de Selberg.
(iii) Sur la donnée $\mathcal D_z$ du théorème 1 ($\kappa=2$, restes nuls, donc la question
des poids des restes ne se pose pas), le crible du théorème B certifie $S(z)\le DX_0V(z)$
pour tout $D>(1-c_2)2e^{2\gamma}$ et $z\ge z_0(D)$, alors que tout Λ² pur de niveau
$z^2$ certifie au mieux $(2e^{2\gamma}-o(1))X_0V(z)$.
(iv) Ce que ces énoncés ne disent pas : ils ne comparent pas le théorème B aux variantes
« Λ² × Bonferroni » à paramètres fixés du théorème 2 (le crible du théorème B est lui-même
de ce type : carré moins correction, Bonferroni sur les petits premiers). « Mieux que
Selberg » se lit donc : mieux que le Λ² de Selberg de niveau $z^2$, et mieux que la
constante $S_\kappa$ qu'il fournit sur la classe de Li.

Ce dont dépend la phrase « mieux que Selberg » est le sens « $\ge$ » (théorème 1). Sa
minoration de $M(\lambda)$ est valable sur une seule donnée à restes nuls, sans condition
sur la forme des restes ; le calcul de la limite $c_\kappa$ utilise les lemmes 1.4 et 1.5
(cette donnée vérifie les deux inégalités de densité). Les deux décalages avec Ford
(poids $3^{\omega(d)}$ ; densité bilatérale chez Ford) ne concernent que
le sens « $\le$ », fermé par le lemme 1.4 et le théorème 2.

### A.1 Outils

**Lemme 1.1 (représentation) [P].** Soient $\xi_p$ ($p\le z$) des Bernoulli
indépendantes de paramètres $g(p)$ et $N=\prod_p p^{\xi_p}$. Pour $n\mid P(z)$,
$\mathbb P(N=n)=V(z)h(n)$ et $\mathbb P(d\mid N)=g(d)$. Pour toute partie $\mathcal S$ des
diviseurs de $P(z)$ : $V(z)\sum_{n\in\mathcal S}h(n)=\mathbb P(N\in\mathcal S)$.

*Preuve.* $\mathbb P(N=n)=\prod_{p\mid n}g(p)\prod_{p\nmid n}(1-g(p))=V(z)\prod_{p\mid n}h(p)$ ;
$\mathbb P(d\mid N)=\prod_{p\mid d}g(p)$. $\square$

On écrit $\mathbb E_g$ pour cette loi, $t_p=\log p/\log z$, $X_z=\sum_{p\le z}\xi_pt_p=\log N/\log z$.

**Lemme 1.2 (forme quadratique de Selberg) [P].** Soit $\lambda$ avec $\lambda_1=1$, à
support dans une partie $\mathcal S$ des diviseurs de $P(z)$, et $\bar{\mathcal S}$
l'ensemble des diviseurs d'éléments de $\mathcal S$. Alors
(a) $G(\lambda)=\mathbb E_g\big[(\sum_{d\mid N}\lambda_d)^2\big]\ge1/\sum_{e\in\bar{\mathcal S}}h(e)$ ;
(b) si $\mathcal S$ est stable par diviseurs et $g(p)>0$ pour tout $p$ divisant un élément
de $\mathcal S$, il existe $\lambda^*$ à support dans $\mathcal S$, $\lambda^*_1=1$,
$|\lambda^*_d|\le1$, avec $G(\lambda^*)=1/J_{\mathcal S}$, $J_{\mathcal S}=\sum_{e\in\mathcal S}h(e)$.

*Preuve.* L'égalité de (a) : $(\sum_{d\mid N}\lambda_d)^2=\sum_{d_1,d_2}\lambda_{d_1}\lambda_{d_2}
\mathbf 1_{[d_1,d_2]\mid N}$ et $\mathbb P([d_1,d_2]\mid N)=g([d_1,d_2])$.
Si $g(p)=0$, $p\nmid N$ presque sûrement : on peut annuler $\lambda_d$ pour $p\mid d$ sans
changer $G$ ni $\lambda_1$, et $\bar{\mathcal S}$ ne grossit pas. On suppose donc
$g(p)>0$ sur les premiers concernés. Alors $g([d_1,d_2])=g(d_1)g(d_2)/g((d_1,d_2))$ et
$1/g(n)=\sum_{e\mid n}f_1(e)$, $f_1$ multiplicative, $f_1(p)=1/g(p)-1=1/h(p)$. D'où
$G=\sum_ef_1(e)y_e^2$ avec $y_e=\sum_{e\mid d}\lambda_dg(d)$ ; $y_e=0$ si $e\notin\bar{\mathcal S}$.
L'inversion de Möbius sur les diviseurs de $P(z)$ donne $\lambda_dg(d)=\sum_{d\mid e}\mu(e/d)y_e$,
donc $1=\lambda_1=\sum_{e\in\bar{\mathcal S}}\mu(e)y_e$, et par Cauchy–Schwarz
$1\le\sum_{\bar{\mathcal S}}f_1(e)y_e^2\cdot\sum_{\bar{\mathcal S}}h(e)$.
(b) Prendre $y_e=\mu(e)h(e)/J_{\mathcal S}$ sur $\mathcal S$, $0$ ailleurs. Comme
$\mu(e/d)\mu(e)=\mu(d)$ pour $d\mid e$ sans facteur carré,
$\lambda^*_d=\mu(d)\,\frac{h(d)}{g(d)}\,\frac{J_d}{J_{\mathcal S}}$, $J_d=\sum_{de'\in\mathcal S,(e',d)=1}h(e')$.
$\lambda^*_1=1$ ; $\lambda^*_d=0$ si $d\notin\mathcal S$ (stabilité). $h(d)/g(d)=\prod_{p\mid d}(1+h(p))
=\sum_{f\mid d}h(f)$, et $(f,e')\mapsto fe'$ est injective de $\{f\mid d\}\times\{e':de'\in\mathcal S,(e',d)=1\}$
dans $\mathcal S$ (stabilité : $fe'\mid de'$), donc $J_{\mathcal S}\ge\sum_{f\mid d}h(f)\,J_d$ et
$|\lambda^*_d|\le1$. Enfin $G(\lambda^*)=\sum_{\mathcal S}h(e)^{-1}h(e)^2/J_{\mathcal S}^2=1/J_{\mathcal S}$. $\square$

**Lemme 1.3 (somme d'un processus de Poisson) [P, avec trois faits classiques C].** Soit
$\Pi$ un processus de Poisson sur $(0,1]$ d'intensité $\kappa\,dt/t$ et $Y=\sum_{t\in\Pi}t$.
Alors $\mathbb E\,Y=\kappa$ et, pour $0\le u\le1$,
$$\mathbb P(Y\le u)=c_\kappa\,u^\kappa .$$
Pour $0<a\le1$, la somme $Y_{(0,a]}$ des points de $(0,a]$ vérifie $\mathbb E\,Y_{(0,a]}=\kappa a$.

*Preuve.* Faits classiques : formule de Campbell (espérances et transformée de Laplace
$\mathbb E e^{-\lambda Y}=\exp(-\kappa\int_0^1(1-e^{-\lambda t})\,dt/t)$) et formule de Mecke
$\mathbb E\sum_{t\in\Pi}f(t,\Pi)=\int\mathbb E f(t,\Pi\cup\{t\})\,\kappa\,dt/t$ (Last–Penrose,
*Lectures on the Poisson process*, th. 3.9 et th. 4.1) [C] ; identité
$\int_0^\lambda(1-e^{-s})\,ds/s=\log\lambda+\gamma+E_1(\lambda)$, $E_1(\lambda)\to0$
(Abramowitz–Stegun 5.1.11 et 5.1.39) [C].
Soit $F(u)=\mathbb P(Y\le u)$ ($F=0$ sur $]-\infty,0[$). Mecke avec $f(t,\Pi)=t\,\mathbf 1_{Y(\Pi)\le u}$ :
$\mathbb E[Y;Y\le u]=\kappa\int_0^1F(u-t)\,dt=\kappa\int_0^uF$ pour $u\le1$. Par Fubini,
$\mathbb E[Y;Y\le u]=\int_0^u(F(u)-F(y))\,dy$. Avec $G(u)=\int_0^uF$ : $uF(u)=(\kappa+1)G(u)$.
Sur $(0,1]$, $F=(\kappa+1)G/u$ est donc continue, $G$ est $C^1$ et $G'=(\kappa+1)G/u$, d'où
$G=Cu^{\kappa+1}$ et $F(u)=C(\kappa+1)u^\kappa$ sur $(0,1]$ ; en particulier $F(0^+)=0$.
Alors $\int_{[0,1]}e^{-\lambda y}dF=C(\kappa+1)\kappa\int_0^1e^{-\lambda y}y^{\kappa-1}dy=
C(\kappa+1)\Gamma(\kappa+1)\lambda^{-\kappa}(1+o(1))$, et $\mathbb E e^{-\lambda Y}$ diffère
de cette quantité d'au plus $e^{-\lambda}$. Or $\mathbb E e^{-\lambda Y}=\lambda^{-\kappa}e^{-\kappa\gamma}(1+o(1))$.
Donc $C(\kappa+1)\Gamma(\kappa+1)=e^{-\kappa\gamma}$. $\square$

**Lemme 1.4 (comparaison, condition unilatérale) [P].** Soient $\kappa,B_0>0$,
$u\in(0,1]$, $\varepsilon>0$. Il existe $z_1=z_1(\kappa,B_0,u,\varepsilon)$ tel que pour
$z\ge z_1$ et tout $g$ vérifiant (Ω) : $\mathbb P(X_z\le u)\ge c_\kappa u^\kappa-\varepsilon$.

*Preuve.* (i) *Poisson.* Soient $N_p\sim\mathrm{Pois}(\ell_p)$ indépendantes et
$\xi_p=\mathbf 1_{N_p\ge1}$ : $\mathbb P(\xi_p=0)=e^{-\ell_p}=1-g(p)$, c'est donc la bonne loi,
et $X_z\le X':=\sum_pN_pt_p$.
(ii) *Petits points.* Soit $a\in(0,1)$. En écrivant $\log p=\log2+\int_2^p dt/t$,
$$\sum_{p\le y}\ell_p\log p=\log2\sum_{2\le p\le y}\ell_p+\int_2^y\Big(\sum_{t\le p\le y}\ell_p\Big)\frac{dt}t
\le\kappa\log y+(\kappa\log2+B_0)\log\frac{\log y}{\log2}+B_0,$$
car par (Ω) $\sum_{t\le p\le y}\ell_p\le\kappa\log\frac{\log y}{\log t}+\frac{B_0}{\log t}$,
$\int_{\log2}^{L}\kappa\log(L/v)\,dv\le\kappa L$ et $\int_2^y\frac{B_0}{\log t}\frac{dt}t=B_0\log\frac{\log y}{\log2}$.
Avec $y=z^a$ : $\mathbb E X'_{\le a}:=\sum_{t_p\le a}\ell_pt_p\le\kappa a+e_1(z)$, $e_1(z)\to0$
($e_1$ ne dépend que de $\kappa,B_0,a$).
(iii) *Blocs.* $\eta,\delta>0$, $n=\lceil\log(1/a)/\log(1+\eta)\rceil$, $a_j=(1+\eta)^{j-n}$,
$I_j=(a_j,a_{j+1}]$ ($0\le j<n$) ; $a_0\le a$ et les $I_j$ partitionnent $(a_0,1]$. La masse
$m_j=\sum_{t_p\in I_j}\ell_p$ vérifie, par (Ω) sur $[z^{a_j},z^{a_{j+1}}]$,
$m_j\le\kappa\log(1+\eta)+B_0/(a_0\log z)\le(1+\delta)\kappa\log(1+\eta)=:\beta$ dès que
$z^{a_0}\ge2$ et $\log z\ge B_0/(a_0\delta\kappa\log(1+\eta))$.
(iv) *Couplage.* Dans le bloc $j$, le nombre de points de $X'$ est
$\sum_{t_p\in I_j}N_p\sim\mathrm{Pois}(m_j)$. On lui ajoute un $\mathrm{Pois}(\beta-m_j)$
indépendant et on place ce total de points, indépendamment, selon la loi $\propto dt/t$ sur
$I_j$ ; avec un processus indépendant d'intensité $(1+\delta)\kappa\,dt/t$ sur $(0,a_0]$, on
obtient un processus de Poisson $\Pi^+$ d'intensité $(1+\delta)\kappa\,dt/t$ sur $(0,1]$, de
somme $Y^+$. On apparie chaque point de $X'$ du bloc $j$ (avec multiplicité) à un point
distinct de $\Pi^+$ du même bloc : le premier est $\le a_{j+1}=(1+\eta)a_j<(1+\eta)\times$ le
second. Donc $X'_{>a_0}\le(1+\eta)Y^+$.
(v) *Conclusion.* Avec $r=\sqrt a$ et le lemme 1.3 (pour $(1+\delta)\kappa$) :
$$\mathbb P(X_z\le u)\ge\mathbb P\big((1+\eta)Y^+\le u-r\big)-\mathbb P(X'_{\le a_0}>r)
\ge c_{(1+\delta)\kappa}\Big(\frac{u-r}{1+\eta}\Big)^{(1+\delta)\kappa}-\kappa\sqrt a-\frac{e_1(z)}{\sqrt a}.$$
$x\mapsto c_x$ est continue. On choisit $a,\eta,\delta$ pour que les deux premiers termes
dépassent $c_\kappa u^\kappa-\varepsilon/2$, puis $z_1$ pour que le dernier soit $\le\varepsilon/2$. $\square$

**Lemme 1.5 (comparaison, condition bilatérale) [P].** Si $g$ vérifie (Ω) et
$\sum_{w\le p\le y}\ell_p\ge\kappa\log\frac{\log y}{\log w}-\frac{B_0}{\log w}$ pour
$2\le w\le y\le z$ (pour tout $z$), alors $\limsup_{z\to\infty}\mathbb P(X_z\le1)\le c_\kappa$.

*Preuve.* Même couplage de Poisson ; $a,\eta,\delta$ comme plus haut. (i) $X_z\ge
X_{>a_0}:=\sum_{t_p>a_0}\xi_pt_p$. (ii) Par (Ω) au singleton ($w=y=p$),
$\ell_p\le B_0/\log p$ ; $\mathbb P(N_p\ge2)\le\ell_p^2/2$ ; donc
$\mathbb P(\exists p,\,t_p>a_0,\,N_p\ge2)\le\frac{B_0}{a_0\log z}\big(\kappa\log\frac1{a_0}+\frac{B_0}{a_0\log z}\big)\to0$,
et hors de cet événement $X_{>a_0}=X'_{>a_0}$. (iii) La minoration, appliquée à
$[w,z^{a_{j+1}}]$ avec $w\downarrow z^{a_j}$, donne $m_j\ge\kappa\log(1+\eta)-B_0/(a_0\log z)
\ge(1-\delta)\kappa\log(1+\eta)$ pour $z$ grand. (iv) On amincit les points du bloc $j$ avec
probabilité $(1-\delta)\kappa\log(1+\eta)/m_j$ et on replace les points gardés,
indépendamment, selon $\propto dt/t$ sur $I_j$ : processus de Poisson $\Pi^-$ d'intensité
$(1-\delta)\kappa\,dt/t$ sur $(a_0,1]$, et chaque point gardé, $\le a_{j+1}$, est
$<(1+\eta)\times$ le point de $X'$ dont il vient. Donc $Y^-_{(a_0,1]}\le(1+\eta)X'_{>a_0}$.
(v) Si $Y^{(\kappa')}$ désigne la somme d'un processus d'intensité $\kappa'dt/t$ sur $(0,1]$,
$Y^{(\kappa)}=Y^{(\kappa(1-\delta))}+Y^{(\kappa\delta)}$ (superposition indépendante). Avec le
lemme 1.3 et Markov :
$$\mathbb P(X_z\le1)\le\mathbb P\big(Y^{(\kappa)}\le1+\eta+\sqrt{a_0}+\sqrt\delta\big)+\kappa\sqrt{a_0}+\kappa\sqrt\delta+o_z(1).$$
On fait $z\to\infty$, puis $a_0,\eta,\delta\to0$ ; la fonction de répartition est continue à
droite et vaut $c_\kappa$ en 1. $\square$

### A.2 Preuve du théorème 1

Donnée (celle de Li, p. 25, « for the reverse bounds ») : $g(p)=\kappa/p$ pour $p>2\kappa$,
$g(p)=0$ sinon. Par Mertens, $\sum_{p\le x}1/p=\log\log x+M+O(1/\log x)$ [C], et
$\kappa/p\le\ell_p\le\kappa/p+\kappa^2/p^2$ ($\kappa/p<1/2$), $\sum_{p\ge w}p^{-2}\le2/w$ :
(Ω) et sa minoration du lemme 1.5 ont lieu avec un $B_0$ ne dépendant que de $\kappa$
(les premiers $\le2\kappa$ manquants coûtent $O_\kappa(1)\le O_\kappa(1/\log w)$ puisque
$w\le2\kappa$ dans ce cas). Pour $z\ge2$, $X_0>0$ quelconque et
$$a_m=X_0\,\mathbb P(N=m)=X_0V(z)h(m)\quad(m\mid P(z)),\qquad a_m=0\ \text{sinon}.$$
Par le lemme 1.1, $A_d=X_0\mathbb P(d\mid N)=X_0g(d)$ : $r_d=0$ pour tout $d\mid P(z)$, et
$S(z)=a_1=X_0V(z)$. Pour tout Λ² de niveau $z^2$, (0.1) et le lemme 1.2(a) (support
dans $\{d\le z\}$, donc $\bar{\mathcal S}\subset\{n\mid P(z),n\le z\}$) donnent
$M(\lambda)=X_0G(\lambda)\ge X_0/J(z)$, $J(z)=\sum_{n\mid P(z),n\le z}h(n)$, et par le
lemme 1.1 $J(z)V(z)=\mathbb P(N\le z)=\mathbb P(X_z\le1)$. Les lemmes 1.4 ($u=1$) et 1.5
donnent $\mathbb P(X_z\le1)\to c_\kappa$. $\square$

### A.3 Preuve du théorème 2

Soit $D>S_\kappa$ et $B_0>0$. On choisit, dans cet ordre : $\eta\in(0,1/2)$, $s_0$ pair,
$\varepsilon>0$ tels que
$$\frac{1+\tau(s_0)}{c_\kappa(1-\eta)^\kappa-\varepsilon}<D,\qquad
\tau(s_0):=\exp\Big(e^{c}\sum_{k\ge s_0}\frac{c^k}{k!}\Big)-1,\quad c:=\kappa\log2+\frac{B_0}{\log2},$$
puis $h=\eta/(s_0+2)$, puis $z_0\ge z_1(\kappa,B_0,1-\eta,\varepsilon)$ avec $z_0^h\ge2$.
Tout dépend de $D,\kappa,B_0$ seulement. Soit $z\ge z_0$ et une donnée vérifiant (Ω).

*Découpage.* Grands premiers : $\mathcal P_>=\{p\le z:t_p>h,\ g(p)>0\}$ (les premiers
avec $t_p>h$ et $g(p)=0$ ne sont pas criblés : c'est permis, $\Theta\ge1$ sur les $m$
premiers à $P(z)$ reste vrai et leur facteur dans $V(z)$ vaut 1). Blocs
$\mathcal B_i=\{p:h2^{-i-1}<t_p\le h2^{-i}\}$, $i\ge0$ (en nombre fini ; tout premier avec
$t_p\le h$ est dans un seul bloc). $k_i=s_0+2i$ (pair).

*Le crible.* $\mathcal S=\{n\mid\prod_{\mathcal P_>}p:\ n\le z^{1-\eta}\}$ (stable par diviseurs),
$\lambda^*$ du lemme 1.2(b), $X_i(m)=\#\{p\in\mathcal B_i:p\mid m\}$,
$U_i=\sum_{l\le k_i}(-1)^l\binom{X_i}{l}$, et
$$\Theta(m)=\Big(\sum_{d\mid m,\,d\in\mathcal S}\lambda^*_d\Big)^2\prod_iU_i(m).$$
(a) *Bonferroni* : $\sum_{l\le k}(-1)^l\binom Xl=(-1)^k\binom{X-1}k$ pour $X\ge1$ (récurrence
sur $k$ par Pascal), $=1$ pour $X=0$. Avec $k_i$ pair : $U_i\ge0$, $U_i\ge\mathbf 1_{X_i=0}$.
Donc $\Theta\ge0$ partout et $\Theta(m)\ge1$ si $(m,P(z))=1$ ; $S(z)\le\sum_ma_m\Theta(m)$.
(b) *Développement.* $\binom{X_i}l$ est la fonction symétrique élémentaire $e_l$ des
indicatrices $\mathbf 1_{p\mid m}$, $p\in\mathcal B_i$, et
$(\sum\lambda^*_d)^2=\sum_d\rho_d\mathbf 1_{d\mid m}$. Les ensembles de premiers sont disjoints,
donc $\Theta(m)=\sum_{d\mid P(z)}\theta_d\mathbf 1_{d\mid m}$ avec $\theta_d=\rho_{d_>}\prod_iu_{i}(d)$,
$u_i(d)\in\{0,\pm1\}$, nul si $\#(d\cap\mathcal B_i)>k_i$.
(c) *Niveau et coefficients.* $\rho_{d_>}\ne0\Rightarrow d_>=[d_1,d_2]$, $d_1,d_2\le z^{1-\eta}$
à facteurs $>z^h$, donc $d_>\le z^{2-2\eta}$, $\omega(d_>)<2/h$, $|\rho_{d_>}|\le3^{\omega(d_>)}\le3^{2/h}$
($|\lambda^*|\le1$). La partie « blocs » est $\le z^{\sum_ik_ih2^{-i}}=z^{h(2s_0+4)}=z^{2\eta}$.
Donc $\theta_d\ne0\Rightarrow d\le z^2$, et $|\theta_d|\le3^{2/h}=:C$.
(d) *Inégalité.* $\sum_ma_m\Theta(m)=\sum_d\theta_dA_d=X_0\,\mathbb E_g\Theta+\sum_d\theta_dr_d
\le X_0\,\mathbb E_g\Theta+C\sum_{d\mid P(z),d\le z^2}|r_d|$.
(e) *Terme principal.* Par indépendance, $\mathbb E_g\Theta=G(\lambda^*)\prod_i\mathbb E_gU_i
=J_{\mathcal S}^{-1}\prod_i\mathbb E_gU_i$, et $V(z)=V_>\prod_iV_i$ ($V_>=\prod_{\mathcal P_>}(1-g(p))$,
$V_i=\prod_{\mathcal B_i}(1-g(p))$ ; les autres facteurs valent 1). Par le lemme 1.1 restreint à
$\mathcal P_>$, $J_{\mathcal S}V_>=\mathbb P(N_>\le z^{1-\eta})\ge\mathbb P(X_z\le1-\eta)\ge
c_\kappa(1-\eta)^\kappa-\varepsilon$ ($N_>\mid N$ ; lemme 1.4). Blocs :
$\mathbb E U_i-V_i=\mathbb E\binom{X_i-1}{k_i}\le\mathbb E\binom{X_i}{k_i}=e_{k_i}(g)\le(\sum_{\mathcal B_i}g(p))^{k_i}/k_i!\le c^{k_i}/k_i!$
(par (Ω) sur $[w,y]$ avec $w=\max(2,z^{h2^{-i-1}})$, $y=z^{h2^{-i}}$ : rapport des
logarithmes $\le2$ et $B_0/\log w\le B_0/\log2$ ; c'est ce qui sert pour le dernier bloc, où
$z^{h2^{-i-1}}$ peut être $<2$) et $V_i=e^{-\sum\ell_p}\ge e^{-c}$.
Donc $\prod_i\mathbb E U_i/V_i\le1+\tau(s_0)$ et
$$\frac{\mathbb E_g\Theta}{V(z)}\le\frac{1+\tau(s_0)}{c_\kappa(1-\eta)^\kappa-\varepsilon}<D. \qquad\square$$

### A.4 Contrôles numériques [N]

`scripts/controle_JV.py` : (1) Monte-Carlo de $\mathbb P(Y\le u)$, $\kappa=1,2,2{,}5$,
$u=\tfrac12,1$ : écarts $\le1$ % à $c_\kappa u^\kappa$ (bruit et troncature $t>10^{-6}$).
(2) $J(z)V(z)$ exact pour $g(p)=\kappa/p$ ($p>2\kappa$) : $\kappa=2$ : $0{,}3126$ ($z=10^4$),
$0{,}2794$ ($10^5$), $0{,}2579$ ($10^6$), $0{,}2482$ ($4\cdot10^6$) ; ajustement
$a+b/\log z+c/\log^2z$ sur les quatre points : $a\approx0{,}1564$ contre $c_2=0{,}15762$
(l'ajustement linéaire, $\approx0{,}150$, est trop grossier) ; $\kappa=1$ : $a\approx0{,}560$
contre $0{,}5615$. Un recalcul indépendant jusqu'à $z=3\cdot10^7$ retrouve ces valeurs. Convergence lente en $1/\log z$, compatible avec la limite.

### A.5 Vérification en Lean

`lean-selberg/constante-selberg/FormeSelberg.lean` : lemme 1.2(a) en cadre fini
(`FormeSelberg.selberg_ge`). `SelbergAtteint.lean` : $F_2(2)\le2e^{2\gamma}$ par le théorème B
appliqué à $Q^2/B^2$ (`CribleB.selberg_atteint`, `CribleB.Fsieve_le_selberg`). Axiomes
standard seuls. Les lemmes 1.3 à 1.5 et Mertens ne sont pas en Lean.
