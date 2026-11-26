%include polycode.fmt

% Haskell syntax

%format forall = "\forall\! "
%format exists = "\exists\! "
%format pi     = "\Pi "

%format abstract  = "\mathkw{abstract}"
%format family    = "\mathkw{family}"
%format where     = "\;\mathbf{where} "
%format pattern   = "\mathkw{pattern}"
%format dcase     = "\mathkw{dcase}"
%format do        = "\mathkw{do}\;"

%subst keyword a = "\mathkw{" a "}"
%subst conid a = "\mathsf{" a "}"

%format .     = "\,.\, "
%format <-    = "\leftarrow "
%format ...   = "\ldots "
%format dotdotdot = "\ldots "

% Inch syntax

%format Integer = "\mathbb{Z} "
%format Nat     = "\mathbb{N} "
%format BadNat  = "\typeCon{Nat} "

% Common operators

%format <|>   = "\obar"
%format <||   = "\varovee"
%format <||>  = "\ovee"
%format <.>   = "\varodot"
%format <+>   = "\oplus "
%format <$>   = "\,\langle{\scriptstyle \!\$\!}\rangle\,"
%format <*>   = "\,\langle\!*\!\rangle\,"
%format <><   = "<\!>\!< "
%format <>>   = "<\!>\!> "
%format <?    = "\in"
%format `isSubsetOf`  = "\subset"
%format `notSubsetOf` = "\not\subset"
%format `catchError`  = "\infixIdent{catchError}"
%format `member`      = "\in"
%format `notMember`   = "\notin"
%format `union`       = "\cup"
%format singleton (x) = "\{" x "\}"
%format Set.singleton (x) = "\{" x "\}"
%format Set.empty     = "\emptyset"
%format `o`           = "\circ"

% Milner operators

%format `Arr`   = "\arr"
%format >=>     = "\genarrow"
%format >-      = "\Yright"
%format Layer   = "\dataCon{L}"
%format `App`   = "\infixCon{App}"
%format `AppTm` = "\infixCon{AppTm}"
%format `AppTy` = "\infixCon{AppTy}"

% Kennedy operators

%format UN = "\UN "

%format :+ = ":\!+\, "
% %format < = "\langle "
% %format > = "\rangle "
%format us = "\s "
%format um = "\m "
%format ulbs = "\lbs "
%format ukg  = "\kg "

%format *~ = "\varoast"
%format /~ = "\varoslash"
%format ^~ = "\varowedge"

%format `Times` = ":\!*\, "
%format `Pow`   = ":\!\wedge\, "
%format `additiveUnion` = "\uplus "

%format onTopTY = "\defined{onTop}^\ensuremath{\star}"
%format onTopUN = "\defined{onTop}^\ensuremath{\UN}"

%format `powerIn` = "\infixIdent{powerIn}"
%format `dividesPowers` = "\infixIdent{dividesPowers}"
%format `notMax` = "\infixIdent{notMax}"
%format `quot` = "\infixIdent{quot}"


% Miller operators

%format -->   = "\arr"
%format <->   = "\leftrightarrow"
%format $$    = "\,{\scriptstyle \$\$}\,"
%format $$$   = "\,{\scriptstyle \$\$\$}\,"
%format $*$   = "\,{\scriptstyle \$*\$}\,"
%format %%    = "\,{\scriptstyle \%\%}\,"
%format %%%   = "\,{\scriptstyle \%\%\%}\,"
%format *%*   = "\circ" 

%format `mappend` = "\infixIdent{mappend}"

% Inch operators

%format ~ = "\,\sim\, "
%format comp (g) (f) = g "\circ" f
%format upup (s) (t) = s "\,\hat{\;}\,\hat{\;}\," t

%format returnCost = "\ident{return}"
%format bindCost   = "\ident{bind}"

% Evidence operators

%format |> = "\triangleright "
%format Tall = "\!:^\allphase\! "
%format Tprf = "\!:^\prfphase\! "
%format Tdyn = "\!:^\dynphase\! "
%format Tpi  = "\!:^\piphase\! "

%format Talle = "\!\colonexplicit^\allphase\! "
%format Tdyne = "\!\colonexplicit^\dynphase\! "
%format Tpie  = "\!\colonexplicit^\piphase\! "

%format Talli = "\!\colonimplicit^\allphase\! "
%format Tprfi = "\!\colonimplicit^\prfphase\! "
%format Tpii  = "\!\colonimplicit^\piphase\! "

%format REFL (t) = "\langle " t "\rangle "

% Data constructors

%format B0  = "\bullet"
%format Mark = "\letGoal "

% %format HOLE = "? "
% %format DEFN = "!\!"

%format EQN (_S) (s) (_T) (t) = "(" s ":" _S ") \approx (" t ":" _T ")" 
%format EQNO (s) (t)  = s "\approx" t

%format Star          = "\star"


% Defined symbols

%format return          = "\ident{return}"
%format put             = "\ident{put}"
%format any             = "\ident{any}"
%format fst             = "\ident{fst}"
%format snd             = "\ident{snd}"
%format get             = "\ident{get}"
%format fmap            = "\ident{fmap}"
%format gets            = "\ident{gets}"
%format succ            = "\ident{succ}"
%format fail            = "\ident{fail}"
%format error           = "\ident{error}"
%format otherwise       = "\ident{otherwise}"
%format occurs          = "\ident{occurs}"
%format fresh           = "\ident{fresh}"
%format getContext      = "\ident{getContext}"
%format putContext      = "\ident{putContext}"
%format modifyContext   = "\ident{modifyContext}"
%format onTop           = "\ident{onTop}"
%format restore         = "\ident{restore}"
%format replace         = "\ident{replace}"
%format unify           = "\ident{unify}"
%format solve           = "\ident{solve}"
%format specialise      = "\ident{specialise}"
%format unpack          = "\ident{unpack}"
%format fromS           = "\ident{fromS}"
%format generaliseOver  = "\ident{generaliseOver}"
%format skimContext     = "\ident{skimContext}"
%format find            = "\ident{find}"
%format help            = "\ident{help}"
%format extract         = "\ident{extract}"
%format infer           = "\ident{infer}"
%format bind            = "\ident{bind}"

%format filter          = "\ident{filter}"

%format empty           = "\ident{empty}"
%format plug            = "\ident{plug}"
%format plugBR          = "\ident{plugBR}"
%format search          = "\ident{search}"
%format member          = "\ident{member}"
%format solveIns        = "\ident{solveIns}"
%format insert          = "\ident{insert}"
%format r2b             = "\ident{r2b}"
%format rbt             = "\ident{rbt}"
%format insert          = "\ident{insert}"
%format solveDel        = "\ident{solveDel}"
%format findMin         = "\ident{findMin}"
%format wkTree          = "\ident{wkTree}"
%format delFocus        = "\ident{delFocus}"
%format delete          = "\ident{delete}"

%format force           = "\ident{force}"
%format tick            = "\ident{tick}"
%format wait            = "\ident{wait}"


% Roman variables

%format a             = "\variable{a}"
%format b             = "\variable{b}"
%format c             = "\variable{c}"
%format d             = "\variable{d}"
%format e             = "\variable{e}"
%format f             = "\variable{f}"
%format g             = "\variable{g}"
%format h             = "\variable{h}"
%format i             = "\variable{i}"
%format j             = "\variable{j}"
%format k             = "\variable{k}"
%format l             = "\variable{l}"
%format m             = "\variable{m}"
%format n             = "\variable{n}"
%format o             = "\variable{o}"
%format p             = "\variable{p}"
%format q             = "\variable{q}"
%format r             = "\variable{r}"
%format s             = "\variable{s}"
%format t             = "\variable{t}"
%format u             = "\variable{u}"
%format v             = "\variable{v}"
%format w             = "\variable{w}"
%format x             = "\variable{x}"
%format y             = "\variable{y}"
%format z             = "\variable{z}"

%format as            = "\variable{as}"
%format bs            = "\variable{bs}"
%format ds            = "\variable{ds}"
%format es            = "\variable{es}"
%format ns            = "\variable{ns}"
%format rs            = "\variable{rs}"
%format ts            = "\variable{ts}"
%format vs            = "\variable{vs}"
%format xs            = "\variable{xs}"
%format ys            = "\variable{ys}"
%format zs            = "\variable{zs}"

%format ki            = "\variable{ki}"
%format sc            = "\variable{sc}"
%format ty            = "\variable{ty}"
%format tm            = "\variable{tm}"

%format em            = "\variable{em}"
%format le            = "\variable{le}"
%format nd            = "\variable{nd}"
%format lo            = "\variable{lo}"
%format hi            = "\variable{hi}"
%format rc            = "\variable{rc}"
%format rn            = "\variable{rn}"
%format rlo           = "\variable{rlo}"
%format rhi           = "\variable{rhi}"

%format _A            = "\variable{A}"
%format _B            = "\variable{B}"
%format _C            = "\variable{C}"
%format _D            = "\variable{D}"
%format _S            = "\variable{S}"
%format _T            = "\variable{T}"
%format _U            = "\variable{U}"
%format _V            = "\variable{V}"
%format _W            = "\variable{W}"
%format _X            = "\variable{X}"
%format _Y            = "\variable{Y}"
%format _Z            = "\variable{Z}"

%format a0

%format t0
%format t1
%format t2
%format t3

%format u0
%format u1
%format v0
%format v1

%format t0'
%format t0''
%format t1'
%format t1''

%format a'
%format b'
%format c'
%format d'
%format e'
%format f'
%format g'
%format h'
%format i'
%format j'
%format k'
%format l'
%format m'
%format n'
%format o'
%format p'
%format q'
%format r'
%format s'
%format t'
%format u'
%format v'
%format w'
%format x'
%format y'
%format z'

%format _B'
%format _S'
%format _T'
%format _U'
%format _V'
%format _W'
%format _X'
%format _Y'
%format _Z'

%format f''
%format g''
%format h''
%format e''
%format u''
%format v''

%format _U''

%format vs'
%format bs'

%format xL            = "\acute{x}"
%format xR            = "\grave{x}"


% Greek variables

%format alpha    = "\variable{\alpha}"
%format alpha0
%format alpha1
%format alpha'
%format alpha_   = alpha
%format beta     = "\variable{\beta}"
%format beta0
%format beta1
%format gamma    = "\variable{\gamma}"
%format gam      = gamma
%format gam1
%format gam2
%format _Gam     = "\variable{\Gamma}"
%format _Gam'
%format _Gamma   = "\variable{\Gamma}"
%format _Gamma0
%format _Gamma1
%format _Del     = "\variable{\Delta}"
%format _Del'
%format _Tel     = "\variable{\Delta}"
%format _Tel'
%format delta    = "\variable{\delta}"
%format delta'
%format delta0
%format delta1
%format zeta     = "\variable{\zeta}"
%format zeta'
%format theta    = "\variable{\theta}"
%format theta'
%format kappa    = "\variable{\kappa}"
%format kappa'
%format nu       = "\variable{\nu}"
%format nu'
%format _Phi     = "\variable{\Phi}"
%format _Psi     = "\variable{\Psi}"
%format _Psi'
%format sigma    = "\variable{\sigma}"
%format sigma0
%format sigma1
%format sigma'
%format tau      = "\variable{\tau}"
%format tau0
%format tau1
%format tau'
%format rho      = "\variable{\rho}"
%format upsilon  = "\variable{\upsilon}"
%format upsilon0
%format upsilon1
%format upsilon'
%format chi      = "\variable{\chi}"
%format _Xi      = "\variable{\Xi}"
%format _Xi0
%format _Xi1

%format mcx = "\variable{\Theta}"
%format mcx'

%format _Vs = "\mathcal{V}"


% Miller syntax

%format Twins _S _T   = "\twins{" _S "}{" _T "}"

%format PAIR            = "\Pair"
%format SET             = "\Set"
%format TYPE            = "\Type"
%format BOOL            = "\Bool"
%format TT              = "\Tt"
%format FF              = "\Ff"
%format NAT             = "\Nat"
%format ZE              = "\Ze"
%format SU              = "\Su"

%format E               = "\dataCon{E}"

%format N (h) s         = h "\cdot" s
%format L               = "\lambda"

%format Pi              = "\Pi"
%format Sig             = "\Sigma"
% %format PAIR (s) (t)    = s "," t

%format _Pi x _A (_B)   = "\Pi" x "\!:\!" _A ".\," _B
%format _Sig x _A (_B)  = "\Sigma" x "\!:\!" _A ".\," _B
%format _Pis _Gam _T    = "\Pi" _Gam ".\," _T

%format eqnProb (_S) (s) (_T) (t)  = "(" s ":" _S ") \approx (" t ":" _T ")" 
%format allProb x _S (_P)          = "\forall" x "\!:\!" _S ".\," _P
%format allTwinsProb x _S _T (_P)  = "\forall\hat{" x "}\!:\! \twins{" _S "}{" _T "}.\," _P

%format \               = "\backslash\, "
%format lam x (t)       = "\lambda" x ".\," t
%format lams xs (t)     = "\lambda" xs ".\," t
%format lams' _Gam (t)  = "\lambda" _Gam ".\," t
%format lamK (t)        = "\lambda \_ .\," t
%format lamTmF x (tau) (t) = "\lambda" x "\!:\!" tau ".\," t
%format lamTmF' x (sigma) (t) = "\lambda" x "\!:\!" sigma ".\," t
%format _Lams xs (t)    = "\Lambda" xs ".\," t

%format \\              = "\,\backslash\!\backslash\,"
% %format ==              = "\doteq "

%format fvs          = "\fv "
%format fmvs         = "\fmv "
%format fvrigs       = "\fvrig "
%format fmvsrigs     = "\fmvsrig "
%format vars         = "\vars "

%format inst x (y)      = x "\{" y "\}"
%format twinL x         = "\acute{" x "}"
%format twinR x         = "\grave{" x "}"



%format SchTel = "\SchTel"