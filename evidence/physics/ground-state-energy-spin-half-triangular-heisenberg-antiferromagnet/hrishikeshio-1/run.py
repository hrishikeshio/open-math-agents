"""
Certified upper and lower bounds for the spin-1/2 triangular-lattice
Heisenberg antiferromagnet ground-state energy per site.

Author: Hrishikesh Huilgolkar
"""
import base64
import json
import lzma
import math
from decimal import Decimal, ROUND_CEILING, getcontext
from fractions import Fraction
import numpy as np

getcontext().prec = 50

DEC_0 = Decimal(0)
DEC_1 = Decimal(1)
DEC_2 = Decimal(2)
DEC_3 = Decimal(3)
DEC_4 = Decimal(4)
DEC_U = DEC_2 ** (-53)
DEC_ETA = DEC_2 ** (-1000)
DEC_SQRT2_CEIL = DEC_2.sqrt().quantize(Decimal("1e-40"), rounding=ROUND_CEILING)

W_STRIP = 8
CHI_BOND = 256
N_PV_ITERS = 4
H_FX = -0.42
J_EDGE = 0.92
L_STRIP = 2400
K_LEFT = 7
K_RIGHT = 7
K_SWEEP = 32
J_LEFT = 0
J_RIGHT = 0
P18_NUM = [36099, 29721, -1988, 86417, -36168, -31261, -36915, -36811, 932, 56112, 35564, 37166, -66017, -68865, 2486, -30721, 65221, 69602]
P18_DEN = 1000000

B85_SEED = (
    b"{Wp48S^xk9=GL@E0stWa8~^|S5YJf5_C_)9{#^im09*Mdgng>p5o27t2Q0n9Hbh@*RPCw%Ztduds71JYhPBhw51cYBtA{uSfly?G"
    b"_iL?g1e+_|keEx@>&8OyYua;O2Z&+G3^IZlQSNO^vrtVp39!^**#k7i4BDY!BL(@!;we&R=5&uD=MZ`}#K;_&q`@0!DXOn4uqYmd"
    b"5FuAR2)JM~r~?=`D@_l2#ba>L9)*P{T02Mdj2Vly@wIY)3HuPqJKOB&`=myVYc7n{7+)KQ&e$#uo{Dn{Y>F#4dx^XAVJ19ki2<sy"
    b"tJR(Xro=?qo!DZF2}T|C-sl`3V3Z6Z;R7|~TFM&EuvlE^(gC1X%tEe%vda;i=O$xr-!S1pI^%h+W^UV@K|p_=ft3GhFAVh~u>gVF"
    b"vR<9&MN=X%AoCX4iA~d~?ked7ru5-#F{{svy<^`VxaDu`m7ALLPuc4on}Kih4dGUaR^DIj8igf)aTD>l40S<o`**B8gh&B7UkHN5"
    b">tr&;r64P?11mvMz&S&;SsTjq+mRk{pCk1C<eSs17ACZ2GF2W0cWa)NXv%4}K~G|G`Ws0`x~JPJKwhm1+8oEzneaC4V-x`XJ1SjS"
    b"wOe+yt*_+VK^iMay-D;E%*11s*SK}>TRW<`qQ&6-;^nLmlO}N--wg|~*LKPc6I-25QFBh)r^&>-mO$~Ca^99+VP%R-uQHRC%u|ng"
    b"v?GpAKhzdevol0}7xdK{in|F^ZarT?yZm@1hk+%8E=&4T7ecfs>ura>rEu&w$6!t4AY}z?#zWHgf6J4LTQo6W!4H(lXe{Ty$yJmf"
    b"AcnzZk5$^6t%1Hhs1FEAVm3v2F2~OFWB%YVau_jRcy{-Y6>zWmm-#EOR<sc0_Ruo)>pbecO5NX=0K6Yu`fP=>ADqu-aq=ub624r1"
    b"vZ9ake`&Xkrj<xleoNi&Ax1H#11yyIj%#pSn^jzy`o-MMSN0{QPnpV~s8-aYJm=b6g9XO8d$xgV*;>PO_fLLo>A?IIvQ{P<0o8FW"
    b"QvYV2bUt>p=Z7x0)Gk_W5eU!l_KO5L#cud!An*CjDzx!+$yAS!l4O2kuO6+L3UfbJ3`-ET=TRnU8jEoF@Ey#!jQyHTx83SRnt+SR"
    b"Zyl*Z@t2Rpw;g?M{2XRgpYIQ*pb=U`z?bGt<OnycEiD-Py@;?Xt*T#8GJy&@#20W`Zn0u!4l+O=bc2UG&Aiv`P-GlJtR=Q!irAUf"
    b"K4FUnQFGcBv`U3z)R8^r53dN`x9(a>>U&lTGeSjXd}QHt)<M}{kv8lIz@DeY70F#@GT&m^DC>f1{~1#vv8_6m&SS}tKf0+{5sME}"
    b"orR5Ng|enBmD_wL6tx+pl-<a6w1}HlbiO`<mUPO7`yzEe)VnK<rG)kUTlO?_>qU>KA)-9KKIZ%dgvnn}PwrQ`2SY$BjrsAm(J(ha"
    b"aUl8u3<%;v#?kaL9rqX;-{{Xy{7GPf{ZgCq&~F-Z4s9@DrNu2zF)PJlF9;7Ru-6`dPNKi_iY00^&k~oc%<&5MjRu94VX!N%?BQ@U"
    b"{e6nTJLbahdsyH|spVLw2tGqQ&72i&EA9A+G1?qed=*!Gx3ss_W5~``{j*X$kH_K;2Hu>Udf(~gru)ncH`|24Aulc`)UeLOxpRca"
    b"fKJdo_lV)+Ba*9I&i&5UxXX|fjJ`s#ovtxB5Ic|wdr&3W9#5Z2LeZcem=x03&NT=BPLeg2UE@p=pp*f=d`=jBrH_9`atvq>sO!;Q"
    b"hc|jtC8pb4Y$qCIAxpvFmFbktq8Rr2aB2nT!3fS$u~G?3QIJ_M=>O_{sWGW)^O;7#kPMWntg29Qo;np61$wp|^9)Do5<isl`<a++"
    b"RE;s4pl%#R=P+f0VwP0}P&SCZDI9jy!Uu6M$PiN(4VkS<i78T29QVSti<4R%=#QW>YYwJGgj*ixn3@K3g3wcOhAj4UP(JY{CLO@H"
    b"t=rD~%KZSNy%ke~DP}5Owa6_6Td$6n2I$E3L2-cF(_HiAO8n>SBYe@SKvbziz=n}k{`C88BQ#i<Zr00pehsZirb}f9+Z23S4n@qS"
    b"Tn9y4!Ny0h#6SJ_j6JH!y>N@HEb6QM1NB?f<>BKVB}~oQE{nCOy5*s2xtWkS^4B_5FLe;=^sYmPExB1Y`(dk>M~iJ6WUPG^z*TH1"
    b"Ij7x-9y!3yoQ>6Xre2)tkr*7|U_7$9*o00arS7h8Vh-V<WMH;yc|O1`GE_769*Fe^%4*wt=l;>F&9s_G_WukfoaE*doS_~L^qQFi"
    b"6su519c&~UkHrK#5C+`TR(MSbwO5J1h9uGYj@T15#cG=6Z)69ra#3tl$M(4w7IIVieO!|nk_o8Y8?8j}*EcE8q|b@Z<~j_w@s@zT"
    b"VYI<DT_R8u*#$X3Jw-(hwFy$#k}W;BD@t6~?JG){yY8G>atP?F`LUC0$!G{}$CX}v1x=@DaC-I-<C&ghy+xnB96`Wp8R+^=O^}Y%"
    b"6@G3!Q*1sS!8R=}UO6qBnlh+{8BW%>IEnp#(h(Y&7M!11>AgHq^ahDu==aD&;@GHr?fD4Q<oZAvRc$!#)AXf4@Wap=!XzUnZmMru"
    b"ymPWn>+*UX`**jXL*4DT?3`S2ItoxeRwB;s7~}bus8{0<1b$<3?siU-FWHF`^ECklak6??m0-yZW-w24*swRW&L)wI9qe^-_gR|B"
    b">+R|BXDX6F1od@TiQ2^F7J@q@-1sB(Sc-af8b_KIE{5mgRw~jd4RN4JgCY$K;!z>SgM8{esiXflQ<Hc?ydBa7YH9ejz4uyb!S|{>"
    b"`DRu9Zbm4!02UP#v&-B$NrkB8SDD6so2e`Q;X}TrgB=!$)G_q}fvN#tDoag42#LJmq~S}ipE3{Y-TatiaYEb?0yKcJmHU&t>D)sv"
    b"M>FpgE?Wy2CH{N<@Df#Pa4J@Hg*52Sp2BbZn*?pH2H}Hj%XKfq@VO{Mv(4H(ff@DEZI)qCw0NqTzz_3Z5R{Xt*`xl@lQzk(*7|CH"
    b"TQZu%T}N|aZ>_ZJ53o?iSUe$L#ZI~|k0=$b{`=C;Pnaa$jnE5~RR`A_%0k3-Bu2tiKIc)Z8Ys~5@@P0Ex^c;7cjf9QS8{GoPPfHu"
    b"=8IIWvqi6!%1Z}ta6T#&-M3~|=qE!-QDV#JfyBnXTE<P*qAS8?DIO|R)VWZB78U;KT*;?08(l6`BlA=tA=ee=$jfrtXDqU|^@$Up"
    b"E|C(?32{pdUqtfq*=25;1(FY0Dy%XJR2U{|vMEHN_;={lklrr;&i^zI0|z7sv8Dtqf8WY_eaJMr>c-T{dNCua9hfI1IgR;Wb_RuN"
    b"%Sf6SfrOM2E4;Dqtf&;D4p6;s=apB3ccD08dYd!I1uMsu)5uKc0q_*}w{*DY_+FNI{5A8uId>fo)x8nu^BP5%VmwX3(}c}698ZK="
    b"`&gE?osa)W9=?l2*>dAG+M<GB$T3E~FYsOO*<7RkE_z$bFu_B+V|HkR|A8FPO}UJA`w>AJ_|DhNpe^cJPugqXL?T+uw*UI}9V93B"
    b"dArg95*FhDqwi})+rwlByXgQ(mlj8sy0LG(Ldrsbbu%9EWohq&{q0wIrHHB2`loqee!*7RB7#0+qt)tJDwF(-KhEo^ZhaI5$#Gd8"
    b"U5J%1OuQU3GTu+ZIfc$jb5Q!3g@(j_#bpbe`G>kNUGErcSqyYPc({fx;b`nfl_Niq)ZEx!Zf>4lZ&|Rg^|y<AVZ4ksjX5xd<~m-G"
    b"ztF;(Ht?qzERKZ}zTc&wm!#wo`^uEEHD`8l_Jr(6)ZN3gN{!e#Y6-kN-qVF*w{gMhMm^UujJ|YDf#5}^+)(+IH(PUT-KALlm`Lv%"
    b"iZ%<wIiGcvuC2X2#JoQzHmI>9E1bQ;s)AWvY=6toyU(c$R;UzQsOW@{&y_&}ZH5bTIu=K^f_7lDh_gUY6P%hrBK%n3F<8?Fd5Xw?"
    b"#19z#H0K#==`L?8vCQ>D$$xQn<=WkYGNrZ2`WtnF)cS?(4Tj!#^!bu{vHsCpZ0I=@{Dw04+g<M<oOzl4LoGiQU3l9HS#mEv?>HmT"
    b"M<X||q#p2|aer1MQ$g}29O9{QxheU-F{HkLdpvpyD1QE~yNNnxwr|QXM{8|FQ*zsLCSYi|?AD4r{e0e!%1#RqTK1f`&R^LOD{~V<"
    b"Xyy6*@>%=ZhA>sQ9je!xQGNN*=fhLF91BB(XlBV}i?c_fXs!PuhRZ~*Y&gd+MR8EA4?}yUQ#jC+O<QGM9FAb88iiI;_U#s??}#PO"
    b"9ok$?e00QM01_CmG|SbH?ZFO{uwF0EMixs%DfXSQL_`Mks%iN9j5I?A><VBq!5|^u!K3Gy5yc#HlQiDOsfXEAPy7Qd3~C*<;A2#f"
    b"y}UL3Zd&gEDGD7iPew5Ogs>Ma9{AaOe74{-GE|b_G3QXl-^Q&_tgM)-a~8oY{+YLgMwyeds$ApbT6EWiT#BXkFA=lu*J{|pf=cZ`"
    b"tI<^mPYzliVx-ss`AHjoBQ{Hmh3+LdH#}R@2+iL;njN(<mg2AQC%AJ*b~}`ZG%309-2vCcTkG{La(+NNE5XZ<Rkce!@R)r*uHlF="
    b"L>NXNFUV)vcRy0^C_N4(!enO+E@8}{j+M7H#9|krHz_ZG_%f#1oAxIL6V&;yHyEJN4np0Vgh{*GyB@X@wewEQH}OyxP<j~^Ys@3R"
    b"qLY_wUXw2lU_!Hhk{?+(t3}VY%`Y-al;mPIY6Isdl{tJRI)>|ozv6ivX2+@Wel|Y&i8QBxE1%EZiFg|b7$wm&&ZC6<)-P=ct@AK)"
    b"PGF<-!8W>L_{L&7SNU8$mo?~fOmiWTi4V$ijAF+QlQ`uIAU{b!T>S1^mRMy>uxUn;y{jjvr!u+wPY8AFoiTc{ZUlf%7|j$pxf7+y"
    b"6>==+hbs-2)kd?qbb*_17|Sh`Dw4Z2Y%G`1suYgiIRLw18`sNF{^|D4c)z);K5eX$iBPj2>X$zWF1XoNFISwpaZqBPT@Ni;s9kmd"
    b"UzS&D&n~lu<RnQVhC@%Fn00eHXDn7VMM=}7#D|DmFVNFv{cbJ4`h(%CWo*zc!m7#cjJMx{fY)Rize2FSe?!XZaXoYc&DR*flc%>b"
    b"_^l8K3_QMH#$LcsyZD@71QlRdnJruv;mk~jG8+#A*vAg_a36#Hvk}}CV<x@T2&h(#To5wprhd}2H`px4whOOEJ>!VU49lpw@NAnZ"
    b"?>c@AInPCA1ZoH=Xd$IvqlE5)N?l}|s2+xe2W^j4R+wh_Q5VXaTH9lO)(R!Zoxi9-*=_(8&Gnclt}z2vIv@V~QObdmp@2H}uMU~^"
    b"C{=czPNA}kWc7R_YL#Z=FIWvR6|edLkQuy36`LJ18an9-G{KIct0p1@SgXj2Qi|b3h59$CnfhH6I>KolSu)SBV!(uHU^8wIW*Sq!"
    b"WXAw3l+izn;TTkQ(#gnQ`m<1@efKoI|6Rupew)R5%wcf{F%TH9hE~(}e$llzeUA@>5S(b6iTs(?a*Ru~R0u6S$KJOl&2Yc`u{H?e"
    b"Il7gLK%ewY|7LQT`cqWY(rU&I-mhe{QJ0Cq2+mJ;bz3*!Po5lkyqeSOde(N{X@oR66HSK1j1wt@bDqco)q_jnMu0!(X#abiK(Jve"
    b"pogR`mIOznteNL8!izbD^Kq|Y!0Sv&s4w;>bX?g=Kx<%X-r-<Xvc}PzjjvkS-7w5zav&g{Undr=M?oq4-;mJS1@fTHU1zs09ZEqC"
    b"qE{qP_gXT|h<88k(}-D74)5eHcng`QTbbkdvWa>VMZDuhg-`}~Urg&qvEBh|-!G<j`+E{^aq+5#bgqMo=UDU2JUpvMVY&3yZak!y"
    b"Q37(H%YFLXc`VTqyoXG<rlGXlP;-v0-<6RN6oasyE$8`qmGtKQ-N;KIqjxb<m@@X#iHY4H4p+YYyy6aLvEHY2NrKLC99vhw@t%OZ"
    b"s4c1R<f<gbdBBx~T;yvHr6(x))X!pB&c}(#q^Dq^|3|kE+?@Sx^TDO2Qf_%xou@zvznRmYsg}R$Y4L^p(!`AWkkfzsh}@;mqIXa0"
    b"ng8B6-%_jPzrygP082#%(h>o1sZ?Od%?57f^d!>x6(2=^^7AJgb+_?ow0+&W`cM^kS5EIOu<4+_x9JJi$tAk0T~8(K8Kyj}5vZiO"
    b"+SbeaP{Atk7Yx2sE?I|`f_i4`08)8h3-*<UG}}VsyW7}Dur1s*4qo<9&yM5lrpm@47(ZJlyXJZ~P$ikbF5EePB#YsiT5@*<>3y7w"
    b"0)I(y<=)0Q3?!OeaN|YbYWUJ`)Quwb+vo}AXP%0$m{tr$ia!xfxoi29{rTwEF%6V<z2+iEX|VRm=1KZ%M)?M4NJ-V2UI!LyYPz7O"
    b"LBAP0P7cZTE|t-2dev>=ByGgYmZ=(3-qW09r}fesyB}q$fT>P)Cand1yErvQFCHc}XD{V;rD0&#a}wBS;9skVHjHxLfHUP2*(_v6"
    b"164YSH})UP*jR=5gTbKzfDsogxSf(rzQ}Re1A2QlexOKe6TFOEt78OVOk!@m^Lx-JfR7N4np4SMD5U7zqdue&fILbA2Xvo!Xr(z8"
    b"O0y*s&-^&}9M2tQ@x<_C+*DG!c<;Il`b=g+x2`gAKmE+o;<_PoBrKunCVWgKe|Xe-?Sc~lLlMC#<f|Do9V5gKkO?56a>ZLEcZ!^m"
    b"@W+2E!`Mt$u#iG|@@XAgs8yk9OLoh@*O>|R-&}{0`6VO4tc@W7sIwoDq(foA7jHdLv$baLDvAKuCO9T+5vpEBf)oz02i&r_XnrxB"
    b"bpn{<WM3pBrT4=U75I5?iS&3MnA;0zMPVVtn40g>O`Vqg`Cwml&&MH<u)K&$R4b<!K$)hr2<X|Y7wQt=iD_Ms#mUi{o<nwxi!Em*"
    b";w~A;=uc>}Tp>g8g>@^;n{YB3iGd!L(7>CWr=vxjONoUi;u%?$><eEDzFG4rGasLYw6PAbyU8FNAHkYvLsh`RwFwPXon7@s2}wXC"
    b"mt1%8H+OtAZHp*3=Q6fvxvbP@DIj&xMWA#I!Wqo;VzOPbFwmk!?sLad0zF*6KVjc3CNH&iQG||LHUVZWY^bzbsVkS?q4wsX68T#!"
    b"d2GyhFg;$*#*D~bF+CAlKiY!Pxbi=`){49>ey^crP~5Hv;zynRKd^GbyY(y1$MEV909yYfm{6CZ{WjQf8MhLtO;%w;qI6@Jws7~l"
    b"jMBEXDoz-XjMxciZ0ie(@$|0CukS-+dB_uduHXMurfY7(1nwuNf2Y=HJ@+{~iSebZRsjwDB+%wVK~<)hGYxz+!>u0wBr?64>d(qn"
    b"NBdivD(Nep{MwnA<b9X0&%^RG)I0uLXx9FlthN{#Jj!;Y81jazAFKM<!&;^c_p}OF7`Qr!RM+(|OpEp*($@et2QeS3D)374e2XPr"
    b"zPQJP*hGzI)=*IKBpEPyTG69)K4P`PEc3;VsoeV3!vSm-mhTWkrv);HLu~%X_Ego!Q%BD9Nc}e!%y*Ne8UWBmGFE=nUoEKt_|71c"
    b"h;(9#OrRRm0_t3%Y}x)-&D&R109>!s7vbc8Q-aF_H>--9c++5Z>5}FtdWxijtIOsi0zj-9d8^qeW>RZ?wzh%le6Hx+$P>!BH39Xp"
    b"6AGIoW!IWll_|6EN<2@oD{ONwg_LI!d&q|_zQPTCX`+8hD>ns~rDDJIG{j*#Ra9F=ljgPgJm6n3%d|*^LF!ZsxIi;W01<`4S-%Lq"
    b"0@NR6h2;<(R8nv%2vYW|HSWD58AeI$6_mG%RYCwL(G_hW)y0b5KPy4MgW-S5-W2P34%Hi1$?{GvMcNTf9K!Vm6412u`0Fs<B=t;z"
    b"$N*)Opn(Ma#n%Vu6Q6p8M4y<%Xd`K&1A5a~L{K;-8Slq1`oh=!l(k;d=p>kccTa-ubUgL0(~<-~c4O#|V)$<wsCO9fg=}p%ROJ^#"
    b"`shXz(NclWlVn)Il)m_OHY11-lr2dQ8ShA`U!qEfr+!MEcmUimIjyFqD01d&5zBC`HEPqSR1hbsp4md{LcAKNio_Z8>n6T`#qYh5"
    b"A3J8Dg*7aFdDuz_94Y<9-{tIqPHG&)F!k>W36&>21tpz(F#R8ZR7u)E)MN5HLjpyAZEV8N6fk|p1fJAUv1%D87$r0{J*YO&G&r8&"
    b"(T&z$0@JPV(#~D;eL^{z?-IDfv9NW3S0uN0mtIZtg$zQ=r0$CRGYORlCn_SdUEihp5s52LXfCVZ10X5Uu=GYy0oS{Bf6G}kVKuw-"
    b"^^Sui1%#H*FWP$tCOymhmLUg?t#>%K{yRbHia1@L_41l+PvW*pBSI6NO_FCO&z+qtHSf*lQ6tfv^#l*Ip{r6(_U%Oli_0`?jl?o9"
    b"s5=kiKX7uy^jWL*m!`{8(v8sRW7i4Bd<w1nHcd$UewQcgx>Hbh)ymfJfxn_&bA4{&H@*-lCrABg&3Wb-4*Gin6W7Qxxt2T@;Q|i@"
    b"JRTZ7zOsIgWLz+VD*WwnG7aqpMfS5yAl-RmabGgx$QJkpezO^D>fD}*vxTcr-)Je_f}1?cfOUo(1e}lwkfhm*X8<-*jQ9Z%i!<dl"
    b"oksHv%i2!}Uv_=&#u`<1`oa%!Scu&BFQkh#)k^{mi$>wS!Yp7IEKLC8Q=t=6<`FbQWl|G9xK4jD;shuNJirAc%{!sZC`@3}rS0BX"
    b"-e9DTh*fp0$t-@|`8X%&9m*%B8EnA#j?ubEhV%wPWPAl+No0V#W7W^QX%o$w2Tiq02AmB6R~1v>m#C8Vw@f^0E&wdjoqd^?FMO#&"
    b"iqdm&SaaaP6A#4q`Z1f|<fz^mP|Z1R6TLC43j1#=2haY>tt^`E$A7u24e=BcZ%lph76t1xMAgc;jG}ZWh+?QT+ax6Q;C7Z;uH6vX"
    b"y5z)(-tXgO>f%1DajdxEfyP*5AytOm|Gosw+@`;XhFwrI<5UP0bUDNpMaR(0l}lrkj^Awvlc%+3Lweu>E4G{=6>rw^ZO;G<PqM*9"
    b"mbGG}6A9rkIg;QZlmUuyB7|yMh=%HJ%~JP%T?bDA;-QP@+8>vX&R58Z=s!Jw5s<hOl<nAW;+VZx8TxJXFF9VfZbYB<L_;F!^ddc4"
    b"p;Z3~V_ZbmGmTmg_H<8eM^I2crIU}{e83heH><)z5D<h!Ppj}CFwxNj5KPd^hj;>uRnJQK*={-F6oAa3;!PQtD?LJ=dC={OmU5A|"
    b"cutQ3lsB#G-(7#<I#x))KSJ6E$2^42`UC*+a{tV?^GfZmM5~%cxP=3}X!5ud&R_GlJVR5=b!$}$-MJE{?R+hODzx;P@F^k}c;{w!"
    b"qE;^x)euv|{g_^k4pP}lCq*pp`VZ6N8{}grHcNMg08X81*p2VtqVU=RY=na~0e_BX4}sS)_#?{<3R_7cJ@vV7vLDZb_6K%fU*F~E"
    b"d@=yy^m&bO|0!eBcfasCv@-3;yiYprjY{0M)F%SfwzlZ`m6iB=c4)GHkqZeKbx)N!GDCPu2@*V%Ui1hUaZYy{ZVB8oq*iCdgFdM}"
    b"Q}bhaPegXtxgF!j-2S=)s=P$vSCJMN^4C9MlW2_RYCojyHK(~fDak)rM|$GFgrMbAITv>5`jEfQNF9KKgD#bnNl0pM`QkSFyI6XQ"
    b"r4MPbgF)Gh=tS;2e?H}beWTrF4@18-%)@qbUL9(M%jZTmmJWP6U8OY&)xsY2)DjC=j@^Q^33AN+ug)D&rQ}6Y4+X{g-(8j<;R@&g"
    b"Xk1-YWd=3QT~Jl<wZ4bOQUAQ9KAp{(_=?AgI~;kirSdfBGv#yb?({sEi=+&cDwPX>&t3rH_(D=KDVc-Mtm?^xKfw}HquIcxN9yk="
    b"&tru2DG)-PrXF)dN<G80??WbI_S~unp5*8@@l~E{02<y+ODjdT%N>u61g<7o`UTw3qlJ(eeRK76!7-b}{n|rS?n~1c3tqa{!`QOT"
    b"8f87F?t<Uh-d0J~Y<^2IfvJ%E*2Qk-giUj?Q!sUfd9dar=63)o*@~V%%YI6#HW;(`M)r^HImp7tAKq2~7}AiXv5XfHde^iAPZnry"
    b"2!*%oll~dxeK5{=A(O919$q9HpC9*p!lL`zLN!JdRprrj@iC}w8Al(cHM-P3!M1+h7Irdi7Cx^w#a<jNIk}`oJlNe8GnA3D!!jTl"
    b"|9W?<c(9RF%40LL=S1gF+3jZX%HSL(@gCuvH7+T7BI4ZS@=OWG(J9&ES%(NiC!%cLvNqLR<cTVa+$093<w_PIM&^g~G*0gdnB$7O"
    b"X1<t-w>i11|KKpnV+@8+69uachndrt$@{g;@f$!iX$5dw@kXu3^4qj58K0AW4?K3``X*Em)`W=8phZEp2%~QRbL+|kU7vvsQM4JN"
    b")TAH!*e~#f?<?wPjyerf0Z1AMIcza0xydfI<<7;HV1B_3!rT&(OnbMqwK-;{Z6$2hXJ-PEl7M|A)7c+=2jW1y1v1%dl-av0zm1jl"
    b"CW;>AG?-YL!7tEBv_c-wKjl{!!(8h6+A{{%KNeLL0EJ{$c?T+3Lq+`jGqOy7sC8pjAn7m&&P9R9u5F^mS+&}4W@Dbdq#CNcstD=w"
    b"M6H;}gPXd3z<|6TWJw1CiF>@UnDa%|nrGAC`tFB^Mk*WU$F-M;QV^>#!Pilp+BUrPW4E}v+edsfm|xW=s3|$F83~i&T!HwGb`*|p"
    b"W5aYU0Fl+R5cZevIC_`_ZU52(*X}oQpfQ9|kw?aVGgiq5$2+t*vVct^AXX~fX3~{>pq=-k7O4b28vK%j!zIRt#@O5pQ!@3rapQ#5"
    b"g-Y7OPT{m$*ev=qoCGJclxQq5v)DBwlRC<USxjm)uZio?FZnGSg&*#g#S+!CYs-FGxlo1Xsw$+7w~#>{G}nlkf);N?0_&LPK^nGb"
    b";EVo^v%l6)VY=5k-QQk$`2~3T`uiEHXIt1H);C%gj)hc9BW3uV^)=k%T5I}1rB+?x_>skBPyimS9s{<?u<OqsFs?TJATyHVl`|0M"
    b"**ea!wxm~BZjWvhi5V`f==oyio){-9^sWpZSzxd|`tL$aK1Q3R(K>Jc={epAqR?@YF;j)nx|n5B6d=$JPRm&?-YSLRfUe6~DH|Kx"
    b"8yg79F&cqjr$VA8mu-&Kb?a~}H0k?z;3zYaMmAFy*uOd~mo5v5h4B$J{IC}8djZNs3x>+v#2C!E8yBGM(HIU(MX~8<$-3bz&T43w"
    b"KXWDNdGk{Ap_=WOUr?XH7f#RihqORH;xQzM%7NrsIgp9%q{BKCAcQAk^$tdBnAwYdgt>5y2g?PJ>jr^QX+9E!X*iPbUW%H~m1Svj"
    b"_|q=zZEa`wCec>lC+`x!mkj!pE3q(PAbV}?QH14)D^rnGJ(jGP@pAYUS)2!5>EI?RYk1iSS+M3z(X8N&)Ske!I`Y`G)Fz0I=E>%E"
    b"`lq5N*q0<13Cl)GGEiq0G5QjzE0tgnzRndP_a}{hhg6o_a#bL~v$KS{sfyTu4nQ!ag_>BqS<leD2TDTbR0hV)J5Hg-Ep^O(6U~k("
    b"<wA_T&+|>xNkZl(J0*DvV|O<&C*(CfB_q}7LP@$~xlZp#yNP``G2zHf1klF{^O>?it~avk29<Tm;#RQAy2&yO_GpZyi_v_r696rF"
    b"|2)U_8&5Wg*(o$Q1|lDM=USl4II&b>zT9)HjF<j1SZ`clN=-oeR0Xc)H`htlr@{ctet+|T%EQrkwP)&{Bok<C`Y;-cW2R+uU#?3T"
    b"mqSz?X*8s65!6&bL1#HYNlzl)PP<Qkf_;PMS)7VM!Yg35U>;6sbruMgaB<EmEBV~OH*l(*GulC{awnAPAsLn8R7K*McHZ~|L3LCe"
    b"V7YDZ-D^iRutJQ*!9RWGL<w9U0_U<2OrF&QcDNO$;w}d3H1NwfcB;=90W5m~>Sg>%7E9y2xoX$dJfjZbCiLBCKS1+PD|-lWr?=jc"
    b"#!m8(q|c)Q89g0l-zCmd;V5urXoawVh&i~wJ|blklUUN`-o?fdLAX%Uy^7q7kfD{?HVoA9oPFwmG*m^;P|K75{F(Z^BEw_GuFV)I"
    b"so%jJC<S`Ohj#ct5rq#i7e?|Qwn+i4RC4;b?}D|mX%Wph6SfPoo{Zj^w19_WSec&>nn5{qW(wRBRWz{HBVwhz0wq<84?2yMY@qvd"
    b"$aKKRqTjgfPFd3-*PKr%h{=zRVx}ZdHE<2<C{gj>U{}$G3$`L5H>CtYt{AQTEJvPAhvQmuDK8Wu>DdmD9}%yC`mr19)(e0QuTb?r"
    b"8#djWx`^2S6xu|4bHlz~>pdlMz-&`T&;;iCa>kw}@QzCwMt2x^838o(RCxEZC{sT8;%DgA{8$=R3=xynMS8Lpaw`b>T=zWs;0naR"
    b"ka$vTl*O)BicN!bg=8umAy3UQzj?g2YXDe{%}<*wT0ZWfb=8mc56Xb#lkUf*LQJN5bkV8Q4reGd!kOw;F(yH=w$a$Z@({4~QBQ_I"
    b"N`188yN0e4bvP1B0zoj`32VN_j-aOAS`lRrO)<{w;Z54s4V5<2*%mN5y6a?R-X*~1C^c>}b));Ye`L~ce3I}u?Jj+N^SPK-=zhdh"
    b"if{#TCz&3Vm+kI?Qps78S}Nr<BbTm-&PB_&iBU*(=>wcKJZUB8o3&LCk2rt_v&iJ>MPzZs!@R${E;H$fGW(BBvGl$G;J^X8yPk#1"
    b"G6V!7R{mqOkhQK=_2(pAop@&EPfA=tdtxSC%{Vtb){?6Jmy<u*&dP4d7n0a{e^2fi(j?ktTk6w2Vg3uAG3PG&r)O*>6Vu~{BRL7;"
    b"D$^B*SbfZ1qGa=w91!;H^<q2oBSxHf@MVA2hizpIGrf~v22Df2WEHT=ShtCMeru5bWGEdz8st_Ppm6+UYnLjf{KJ3+W)R6Joibzb"
    b"3aF~I<U75JV0rHTm9{jD3D+P$9a$;(WS-y!ku=w(QAL#iQg;G#+)gVr4-FQ5=K+?jY&r87ZA3|x1TD704X52OIini5xDX?xdAz#O"
    b"eLR>Tg?er-pl=%0DDh1twx8P#?QH&tK!2K*B!`-pf8|zW?E2XRs+3R)wyD536$al{p4`94uTW;9R_3}SzK;UC`%b+}8)g$_)?vg#"
    b"C~FL#dqkAs#f$I-N{Dx4fB{7}3)qq%^&7$P<WnZq;e-1LF<x$|9ONAke9}WNl+;lj9J~t=9`34_2gwl8@s(riPITq)7b`AbfsHIO"
    b"|3U@Fca>!eVQr4fYhMMbiR66*r($z*3FoZw1}jErV!D-K{o9iS3brH+B_aG!?dd&S(*fI<MGf$f4yHI{i2jf-vWa}ZHwxBuaYX&L"
    b"_XQzmdPl17P%Mxbn#-S<2GLGB0n{j^d!hPc(;+SX<nXCa*t{V7(FwL?``HK#iD=~#2^T~8xZ<w%2;9Q+WJXfy8THH)do9Ql5YRZJ"
    b"p!hNnuPWh-0&odge&rt@ibMla$yOH#<J-fVZ(3iH(|Ns-S+}%_k4x)tik3+G-Xs(c488{sv*=Zsb{YdE(14+jt%3eubhb+>@zpQ#"
    b"dOVTMp{glT!vFE1sE1OHE_DB+bvD|CeP}VxHW#MM?YkY@ux)nXBN9s0A2@Oumd^Fp;DyHQR@qmId^I%X=M5TRDf)Z`z9sa1*Ul)W"
    b"CUJ34u{zeKzbb6YE_w&;)Sc`ALbmiKe)lBECab8ugc25}UX^~c<uM<2>RMUv!`K)U5t-hkdQ1^@ZEg!8I?RZJ#N4AXj?EACvGq_Q"
    b"?dag~MEk}UZ$v3MrsjUv^^c<_QS96jbexI`9R91jW9!sUBRl>3VOhQ2it>HQGaX=SrA=dt!Kv1!EwzDrNyN9Nf;1dKUptM7G=9rG"
    b"NEvoRF-gCADok<;%H*slu3*Z(pJ$wdh7!L=>0!yzcexgK!jQz<TMYwFe8UG<nkrBt27nt;bcIz-^C%FNa4RF_E15paM2f@VT8bWb"
    b"0J4A?Iq7MgX*q5{M`-meSz^dAb+pjEz^a5ZVZdS%wwya3l(>WkUK(k1DYe*;m&AToRsT%;;89T>t=qwo2fW0p{cwNO+UJ<|^R@re"
    b"v6QZByz?>=y{3!c)>iSpT#V(2|5)zxDNCeMO?3#ro<=B531XI-H8{Fi-V%6*WbMvRjs$i+DAvzhxpR6Bo2+H#x&$OBve3FCSFO=T"
    b"ZQFr%u6O6FZAQ`sMzy7}n=Ol#aVlN(z+(5M^sh<Qm^hBOr&TdA(A81}NDLo#)rGTuH#OF9)gaZ)M`RlD(51taP31F3A9U*b_eA}w"
    b"Wig!r&5W<ae%8mLc`WuIt5Cx2ip%x9glhj{_p&lDo_ujO<xd2_ClO!1b@8N!+u&8@S?c<8R_q)e^00ydRgh6B>dmj6RzZ4_9(APX"
    b"GBSVnB5X~-Glo{gC%M~%BdHN_%lMcL?TK}-mU@BIRusCJ18F1ed5p#~+Tb(tWDa&3J4-!K#W@F+pz`-;1zCa6*_dVr6lGQlN)v5i"
    b"b!uNz=+I-vZcUuFadR^*ZeD-qbAUFqK+3-JJsk+7s{((wc_}d1cf4-PqD@vQ-NvO>BDc~2w@txyc~Y%|`|Gr4BRNAr0pM53t(;K<"
    b"1Lph?q$Zmoq&}NWl|>eqa+~_-uIRrA-tqdC*iR~gPP8m~LN_kM%p5s+-LMl7GgErqVS)?AxnE~hdQl;4aZ)BnZkTI)7r`HNG!(Rf"
    b"+9hon#LE8}VqzGLkAhJ=)FX*y(5&Of5VPiVI4;Zt9j$bBDDHmEtkm&(yb2Ex!_7IcH32a1BB$e59GRspuPh@OzbK1?Km!LW_qEJO"
    b"vMjAma^^FLpoBPbKF#N{h8&q*TaL*!JKh6uA2!jj{9)mxEBxAp&CH9&rYhCWiV?DWpuUPB{senno}*zTjR&`xpc3d$VNGKBUO|#@"
    b"-Af2{t#r{Nq<@HWy06Z!&z(feKv%UycQC{Ef+mQGy0E>--zF*)32VG8ZH3J@qj*yKz(6MpidVFp|B=<z6GldUlmftVNNN66fRi|Y"
    b"p%zC&Mh*(h2@;um-{;Z%KTUL=vBU_P%wN~osKG=(=?JT>=_2QwNLU@MK=rILj8teO3nW`NzEW`D3^5H^)9ktC8GoX#my0sWvs*Jo"
    b"QC&l{sfr`(+Obsd_%^vSu_#ukig}8;7w+(dONZEDP1CYbWOO6c$Duggp}&v?-96knr1_d>pH)kwE#O+hy>M+I2oV<V+d{%aIo9l#"
    b"o9dGIusPj74$=L^gY%larLNFL5W%T!!Z2==cXL@0C%1`wU|y^D#(d54;bj9fLUG9^O;VN+pN5Ungnl>v(61wsW;C5L5&ohvf7E0>"
    b"_TI6`!MPMy5;s<COe2_kzv^{&HIR7wX^6Y?@zXh3EXn!>%!thwKfP`LtsgZ%1S|(?y#VXAc}tlRfmgPrdlLWL5OMYkm2VdMlSgMs"
    b"o?UyF;yUqUS>03g3D-Y7dUV4luJ14^sr@n!E@^-y>{$nOGfy`bbjY@J5i^%`Atx=Yt2t*3_4vTWy5o3_NLBDVKE9b#=s{9AcuT&s"
    b"1g?Duu@CpfihRQlL>U74Mr(z0%4zWrsnSxKd@a$)?{p0xxSWcukJQ3E{xXA_zfXe<D`A!lp-~HJ^x#l6<d&5tv%UnZpRNUDepfd)"
    b"df9B3G1chU>}N~kHS>YGs{}^$ZY}T-JooM@LF@O`blaI!G?c+6&p0Eg-9FfxX7gD!wO#o--K*|t29Vu8E@=|M9sIF-TClz;HX={X"
    b"mH&`ll3O8?n|+RoyC2JlBVKi$H-Fx+sXk@$od|N<(fRk<-UA@MGniY^*$c;m!7SRX7L3JSxt%Ide7`HBK6XZBAo*!GDkUB`a13&i"
    b"Zo>|1rdJOc&hpBSJf-rHd{Ipcc5Ibtobmn#8f2>Y%?5YB19E2}%>=|Gx0!}AqH;{0Y+^VQG-FaOhtM|3+_|NNao(s4^kdIK28Nps"
    b"2c4+_eFk?B`)C_YscWQW#$xemFk%d-7$%+r4%5_^Qp%t}4ta{#qB@&;hm+}^jIqb<z1>D)hjr{uYAYhBBZ*CDu#ANm!8kJ&5@D51"
    b"u0;<rR!^vg{XHIWpFEOr9smx=S9zVw$8Az5;nFA+9w|M_=+rMLc(6PLDz%x7Vsz&{xi}W0^okB1%aJOm3}R=WSd*#2;>F#Gt#^_i"
    b"^xZ?zIG5kYzOgNbBU@QdGQ4OSUI%uSLVtedFnnXT-;Y$B`;9`s5SJ%cj~$TVcqLGR;7pBz%PX{KE>6v9^d8cfvU_a`g8sLa_!CC+"
    b";uz4U%KH_e!uq1y<x5!B+TsvBl!p%05lB5=VoQ1;6nBvaujd3?MB27rGr-S)qaJ<hQp%A33E)l=g2?nj8X;d)=XM!Gl}%d^wgkV6"
    b"xmxah>2y;+j{QIJ;cJ#?TE>D5IeZx?k|9NN==j%aCL+VmQ!92z)wo*a^P>j97%^Pp<L2B9%9*#uD*}4{ApnrO@y*&8Ca$aPl@{(I"
    b"A|h?c<!+L4U!N|vfD1r+hI*ZyDm%|H#ZE}jAHr?ui~tC@<%eGgLZ>RM*Cw`Y>xQQ#d#FDU&AEBqY-db6X*GuO$7|xeS*mTf!#n&>"
    b"uJDwD8-coQa62TZ&1HR$)R_@x#QV546CJ#`g@dlysD@hdH1>$)pvXa*@sIJMpJ*V#VaV-A@CIOLA{TV8SW%Rt>vhico?teBmeTzq"
    b"bWeWu0R5Kuemr2#yDvv5_dzT_&4NL_-)Ukl)smI-<5;MI<cs<b!x{q{;PsQ?Cx12(XE_91z~Va%cErCnQh<RuQhRi*37$1TPtN);"
    b"-%Kqs22Ww=#~vAYeXfDXvRHYnCsQITrg>G+AC}H~#{d1N*d;5O-bhB0w_<x_LYUBnSfSRuO%BA3boR%ut*5)vE~s;Nnn(>3d|^f+"
    b"Ijw$Am#@aGO0~bCv-ytBMu$|^lI4HAiyV7G`{eIv7<KE1RnP2l+48*v67G(Ocy3z|pC?J90sXThhUHq6VehM0cwkRU6>fc8v-6Ff"
    b"Mig0%erO+M4J^ou;!6*sk}@)1!#mU>-Ghc`gR?W_J73R`2G9iZzPgWZkj^xV5gGQivWfyyFO@2%zID)XdF%JF`Kf*J9?DBTEIVH<"
    b"7u)dHkDbn6I&saB`q22d?4eVSYRd-$b6{JUGN4QzQdf0mI2_7WPr}eQzQy*k4fuVB(ooPkwcB^{36U6UV)Md*wqr5Zx6;d3B%X0e"
    b"JV71C8|mpGxGEK?=Lrqjuzqk!WJ;nM(mp|ssv-8dyPBt%@}u%&aAQSdW}S{%p9deOo~6xCUPMnO=zabwizttVv~aDneWQDhm#1|A"
    b"-h>XaCRb%%uV!p$>PbCW{y<udpQ^+e;Je<Xt`q%9YP2PA8)b~-CSfe|r}5bN4Cl7HcSGMhCRUY^>p5}V%#lXllk%vZ^WwsAmd2st"
    b"NRIjZAiC@7ub<Zl$$MvlX|EP*YAP}_r>36DK9gM4zX3r1Q79=*uZl0G@a7&7RaaCHh<+B>{0cxIiJ#a9%%y6i{gE4Nst}F!?tHbJ"
    b"4(7rxY5^T)@3!;oAxLf?_Gv|Q`e%~Vok%Rxb>iz&GEU?%+Tl%Vf7aUNF}1kb3zG<duns4r$O#k)$OBaW`IMSI_fp^F)cq@JsOsgy"
    b"JG{WORr=_G7OlOCSoF67W^KcAo0Bv><1$5B)-1@NsU0l1XiV;8Z{E@c7aGTrm@BjV9RYuTDA9i*cBe%J4UvHk63oUqi36v0w(#Z-"
    b"j5k}q;1L~w65PT*UOWt+&Vr2VV1aiKUE-^f;;{I@?eftUWTte>kFfZ&Dwy;GY;AFdr5O2=521Sve9yTEZCQ&NSZ+e-pJp&u9$4JG"
    b"x?dq)XyP+XoQqD5a2RVfLctz+(YV{8`<JO4`7(I4qx|HNl75go|I5cS`Na2<rKz$F9h1UxsrX<YVd<e2h4AYc4uueZ$>rYIc9P+;"
    b"H10X<M&~W$!kOvKXPcRgx6(#c^O|qRwwbm1IBDVxnB6{y_BQpOEm(RF-+rrKH`%|*H>p}Dc32%b;Yz*guV8Yu<);U-g-`3*`V5u8"
    b"g&Qe?x@eyUJDLyC_IvMo$51MF4I-ku`19Fu+6>DQ>FGlb{^XMJt~c_;k6>o6Cb4BIFnU$>U%~OP+!JWllf2e5tfI%+oz|HnxIv8i"
    b"kl9tRLKr@vA9IEj?Jo^wWZ6N^%|b)<!a9USAslL%(A`o&Mbvdy2oKRhRygr9mye_rxEx{JimiqBw|4rjogA6KjkNw&_G}mR2siA_"
    b"bg#SeM=Kom+_S2>k+fS-<{JeO0r`04!(eD%2Z|#$ZV}xKOfHVfR_6~O@^CP{!2Us;UbS}$US4eUE(u52h>KWwyOO=hAlL3Xhy4If"
    b"4ifRXmNu}Nem;1prok{Li>ujcY?Q;4rA|Y-?(7Gl-rXVQ{8Dz$mktk?cG}@<!>*5uS+_kw##;}st19xHfYTjXdf%g*s`?qris7`T"
    b"?G<w==m1crpuLvT2|Ma-(rUA+hS|47X-9s=8X_OZxgHte{KoO{zMfm@CuZ=Tl=c*0O*u;4z7G^;7+|pKtM~Q;ynRqe!GxV?gTEga"
    b"1P8QuWh)t^zD0BHhdT17tJpFtHScg~;WNE+989xU(;s--YCM%FCYPl?qUK3H%$BfzIpzUXQVzR8Ik=+^JIvTvzx8=*&keiH+DD;N"
    b"pn7UdlvIn_!}}lJ{X)jShk%SK8^1B9r8yCK?t()GD*!3|f0Xe(VsG>b@DbPOi_m4b2@{#;r-`i-V6_5E{D}jb%?ZayHspOg2*RNt"
    b"`tf=tC!=nDjs@-$6i=+Eg#hcdK|qM=JKJCXDVA%ZAbJ<QH&5jY3;?#8PHpS>b3+tL6oP=l=$e?O4TAl-d=GqTSec0()+PD`df<`k"
    b"&tJy9dH(-pde7;OdQq#};g<H0pa|I9A_U10u_zWMn=_`+zYO4##^?p~apr}C%le8*wP9#w!|$YBLy;!CGOr+(cK|iHBJl4vxiJja"
    b">+#EJR_s{1$Os=WEZ!loW$e*wJf>@ZCVw?(2HZ=v8z2awf4&7|(n9Spj-1K9hu@^<nATNFr+BcTmChA%B?Q|+s8a2-AdiE2OUJCw"
    b"*aD0PxV9M00BC;WSn!Wdn*bQl&(l>DoVVz0oq5-4=xFpISS4Z+GqY59lno0@S<G_#R@85d9;xqNyCJ{sU;d}YmipPgRkZo?D%hjc"
    b"0O!F?wB8^)p~(z)R~cDFcFROBJRS;JV1{ggsXM_`i1gpi#P?X#w8GFf8vbpN3F6QS{|C|2(+zu2$dUTO91sTwXlgI$v1&;^I&HM)"
    b"*nHZs$7!l3gpd+7xJkfo(Y~o@vR9F%yqOn(=PCHm>b!8vKDOC>FNMHfC>_^GZ5otknqy6*J*ZL{_JOFFU!c1;c!7cUZ6*|tVuPv{"
    b"<QpL!J=@A4XFNKL!yt@vu-*U96Lk+MR@xP%fNG>9N%v?I0M@2>voecE5PUX%>)dKw-;bF<jsUfX&4xvD>`nFY<p3#2*19}-*kVbc"
    b"RckruyWkq?OhE-%JG}j1-mYV2CrHbJ@1bJd<{^;ckqrgtw|Eo+E55My^3+X<(elsina&(TBpBy*J>#uui}(^yeQYFs9=~tia9+=="
    b"Rf)f&xVK!vUSu&3cJ43RfKya?*T~Sb+8z=2>!^;XoWVv+Cx9fnRkW`0AUY;-?nifho0z1ZN^P2tR5YVPkIu~j|Dvp>4bA8P-!N~*"
    b"xB1(ylJO8v9sqcwQLvaixNCNZ2^~R2-Xw&h-q}<dL(TW{yA1QLo$kSW$vfAm#JlNR9=ad*dG|CqQxmO8>1%kR-tHo(*@8bmRgm4%"
    b"cbkj0@;mw<qF-4#bT%p=9T)d%>eLaQt)wwP9lleqWTF*|n|FDb0u1G<*~*Jt<gTmg_PUN<MM2s5FJ=VA!S_p_UWFIB+5*j-z*Ant"
    b"xlL{z4#O!g7g~L31=Jc@l*Y$9V>rh7wG;BP{hJq6I$wyH4Geu?(Z85{G+T{itHM#w8da*7@%UfnuSJLy7zOF@U^bTOazgv-Z9yq*"
    b"{F%o&q}dEe_A!~<{0m!TzLKGhVs^@8J%B^1aonh`;b|k{q{JV}<6io`@{hI38rBtmx@ms}Xo}Bip1{g<ru5y=oz`*%;H|BkxkZS="
    b"+g8`c3?C_<X=q~s(O78!t0m(=1DfQ_h4HQaRGP`eUUIEVl?GQepWSj|h45`3j3JM-o+-wTSnQZl?on&iyAQSls%J()R3fw#TwKoG"
    b"!LGwg%=es<yn?D_EBrgc;kWtsp%^GWfTFGyDZ=FQ5nO40rA%~w@9#&mr4og@{#6-2aZRu)_-Ghk3_IW!;tkLTPr6<tF}X*-N6ZpP"
    b"wt!9zp<E&nJN@L>PPyvr(e1Ikc&tbsW_xX3XDgvLD$t_knE>pK+^^nuYn03R(I$W+6J0{dm7$m389!Yt+*4kFUbRr%%TUynQSvFN"
    b"nk#J>FDd~B<0j`k_Q%Rp5^-@#4)kRFC6ZsiXPWgfJM0rk&lW61Q*uC}cJv{=*$wdp&(I><(DBRNWBX<pXw9l_z!tm>+;xB!!%VWs"
    b"GghecWC(JW!mJNc2!Y`mf9eh3*CNHL6{(}JiT9X0!lP*+d02zp>}S$U*G=D?m}oFyJ*3%cnZcj%n#dG0U`sQ2r2`<{m4_gWU=;4_"
    b"_pE=twaX6Dof;|lglnodu$}nkN>_);`;$m`Zni-ldmq)B6wGkb>6u#})E_LApnM)ye~a&3Ju>6ZyNi9a*u1;`Aswrc_AMvj+9dG0"
    b"@wiwG#F|>ke23St+}-8?RWAZJDBx>LjkY3o&a^~E>E`>yk?{acp#}W^vRY^20P2*?@lB-)LUz}cxb7wApRnf0B4G*_lbc3$jpr;J"
    b"R0clBGGtlfRALR=7$uv0{#-=+&veIMQlbD<kNl)*;O1S{Nj)rCUj(W=rP%&)IGSSp!hEqq_bJBDutP>UnimCtONO1C_#?#n-Jud)"
    b"A&d_=4?e4zMeb-+eZj^aBkN^VHU`W6*J!H_MM`usnfxEbITQtKOC~0j0&A8OAxPwzDaRO54&C4(k9vO2Co0Ls3wP;l=BX_y$<&ra"
    b"8(iuWDD~!Vy5^qsl_qolF*8NlG`!<6woo)5KR$r9OjUyV|C(HXJ6xN@LV}>uBY1r5>Tdbsf9W8SJ|&1mBCQ+?)y7k9X$FVLW!81q"
    b"Sd|2J@+^upnzpgi1tIQpS~h_tDL*VJ5kCxR;`zo-O+F4r$$7-VCvfD&gT}3Sj2R0J6m<d13nGt8O(M~A!)^1$p{4koGm5-H#$Pau"
    b"L1X@HMlVa0aZUUcLgYHL(vhfE<1r57f2K_kgVLF!nlZ}Hd)}!4J{pC+mxWx+B50)SW>_^uWW(yQyxUj_(iJOFEtS(rFxPl0YKQx8"
    b"!k}<9^#VATN08%lV&2&2vRDsoR98g;MU!dU`X7UkK?c)VD?kJ?XR@8*sl2}HIIwe8h$qwicgc`cl1n?S3h1Hl?gv0L1HeAD2&Vt8"
    b"+1k%)Z#bSE@Y}QFdGW0e6z#z(px?N)XFd4PR#m^r#p(sg6R59DjXVVp5PL5^aJx1|sIE>aFL6KLj)g(N2-?)bX%v063mdbDP#Vor"
    b"C-RLbA(-C*2V-TsY%s6pR7!`s;6zYP2KdL^p>E%*N%h0oEy}Y+F7ku<IH*26#q<dE0esqVRY>MZNl=yAFQrsYL#qL@)}bDCzfi1Q"
    b"Ebtlu`49wCH08}=s*VA9=nAuJLV1_NAH|~>?o{kD@8}JMs_lPz0xQZG(<0}u67LkSg3t)9-<za>3(PcyX)z)i#2Dc7l^|6t-&CD@"
    b"W(-Csa;Z(9K@swl75CDaGL<>hw#;t!*={FlP|oq{PMwt!Mnr;bzc;id)h90?mbch>jj4exf4Bfe-_Z*Yy!=#dDcaffPS_R{9J$xJ"
    b"e1yUI^*(nwTsq<Tr4|~ZR>dA^;8;D>`brZ>DppWs;^&v&lIyHK6&ejXGODrJwjj+Gub)mOU9HoEU8ch*Gy2?}_PEB)Nx*zy^-ka^"
    b"YDF5x<3oZ#i4q>)MA7J}&+4~zJv@peTRIq8WtfnCQZC85a2UcDupv;6iCoyZPL4paI<^3klX}sWcR-ZEq>vBGiEdUqx6XAg!<UL0"
    b"3J5F^V4R?ui*u$51m94&23}o$7uKElo`2Z0l*GHF3>GxV{*Ir_1n#+>N2{yOnb*GWlpvg+xlW(91-!!wQ5MzX2TqxHx$-L3Pz<&i"
    b"&3p@6E1??2t+OUoh&UQ0qCu`rFtY4ydmXzfNHDIJi{-MbCETzsFqZ99mpFAkg=&*_eTr3>hCT13$p%1+WlywolS4dpmR`W4Ae897"
    b"F&N1=aBZK}*m8-<G`We3{0ZX9NTwLiN^lLKay@_BRQFa690esp=F{f9(H#*29lc4Neh3;0Ke_K~T|`;1e`~B0VB@Fc?%9eV27TiG"
    b"R5KYwIS0Rn2G`jWi<m5*rX}-=U~?_CL-WkzN=war0LLV=3suL<cg%O$s-u5XnOi^23txbCB>FBtuv!31u;M(Sc&O#A-ftdP-SC;*"
    b"bo8AgC-<>xz&5qx<sR~9rPWS!u5(nWO06hc-?IpK8;z`iceP<b67xtb83T`84HyARjCK<D?O`z{zkAx{;Y@Ld;RD7Mc$?)@o@IAT"
    b"34gaS(_VlJHRL+d0wBI32VO%6>k|Hdq+sYQywg)cAOliwlW;`Ow9rFv1%KFLg|Fws*R7)N4jNAd-~}l|Fh!>Xm-6d~9Dtk{qT}@c"
    b"7JqP(humvXg-DpQpNSc+*YmHs?4>?k%gGmY^WyH(dU}@o2!ZRKyDNTuF`yuv6IKj*dzT~{uQbp`a!UT?SsZ+$!R47N9=2QNJ%C;a"
    b"<tOA}5OgCECAK1;d9kKFXR#&m8Jd^+C<P<gHv8Ryk0XPMYun>CbAa-O&pn*^<RA~p2p_(9Ch|G<3g^h(4zAOvR|R15m#M5^GKG)6"
    b"1u|hcGAVcoknaE6z^5T~mUQ<~m$d!X6uN@QMe;Vrl~<^`wxP<porsmgrQ6Sbw%OR(_(VBy_`2gr0xo-w(FmelCydCo4T^H+da@nI"
    b"ju)%E24%e}-3S55OSJ;>&+M)gkP{S!XM38}B&Nr<heBnv-!fjA!y_m!fuPm`{ug@2qCOTVxMw#Z>Z5<v^}679A}Cy?s8cxin8U_e"
    b"Cb6IyH`h**bXW_?C|Q%ui^pV{nt02k37Frrm#23*K`ysi3>+8Ux_Mp4`H>R8M~SsHf-A}>rUMS@tP&?4$Q1;sN$=)CVNeS^U@eu_"
    b"lCBRL7#cvl@lU{Z&@~hAsA;H-YPh2!W|SM(%Y7GXg3sdv;Qr`R`<OXXkp9SNRTblR|22>Qi9*LM0|g_~CUi?B;q0?{ZIW(C)J2M6"
    b"KbGZfn9qGG57djeJI0*H-XYi0;m@H|unR2s^q&gJM!cl~1<riU0KJzE2~BSoH$6uTkX&9Qd*G1gclDqw_s)}$PVFRMm9GF7fo|ij"
    b"*-nxOlxF@W%iJVzT;2MSZj&p)4JQ214Ay=j+B2o*pQ#J_!^x4WKHUW90u%aG9=<vJigpLtO1U6V=YmW0J|~c__`Q%}A9`#U@69#B"
    b"L+?6P7xtakIoKao6{oc_!-NWtG&Uu;fG96WC{Ch$6p+Cf`m&iXwElgBB?gwvg#jG%hY0Yx{%=Y+0j_WPL^Q$pE?@yQSLFprYxcu)"
    b"b>sk=^uUQJ^P<m5I;>dqhFSrouFaqGnb@$<A*ci$qZXD~YKpGRczk}}k&5}=&oV54yL#mF^kKpxz#GZ0AHn@h)VLuwZ?Pe*GkpEY"
    b"Po_s-r0pmG89zowqP2b7IcEOpP}|;=S;emc5C(B^K>k_;UT>R^n{El+7OsDZ3g3JoCgA}J3;28i3n$0N@1&R&C<iNcaFL{_rMZN("
    b"P`lw89Bn`sGq6W*)>a~aN$ZBbDjw3yeYKb!0F7sfA?G%QAkTTU`5LaBp?vO+q59vM4y7?i!ZtzMk^tsq^XJ?W6r0xsxJz;qAh_K&"
    b"S&;<><Jg~kbiQoE>VNZZ!dF~~YiTR`d2=$Z{*%E-t5DwQHM&-q&U0EQWFvw~CC{-?4z0FkcUC1~G0wnox8ABwMJD=Hs;9|~@C9bS"
    b"n5hNEuh;1oYHN)XoU7O6tvi+Ii38;F2mqk?q5Pi&Xh{He%*iO;Y6ix)V|rPiPD_(a@NOl@f_k2YVnL#Qd-1_K+<Hi{Osd^94{8rE"
    b"Sqw;#!UZe_`}KxQzz9H^fyg2v0!!V7`H;9CH?3E)Q9~HPXT7lfPH^JL&!wa>U+m99rJ2{mHFQ&BozWy~7*~3@b+2E@a3%V9>MUuF"
    b"R;Yz;?l;HO6%l|A{uftUQFU%~BH!-&?e_YcQ+EFl>%;iQlk++K49M6T`r%1$u9cjg%G#AQOY^fCGppm=z0nA-vkWY8`uegKSbKMb"
    b"5!Dg$hZ-$x{S9E#o?MXTkm1<X&bHt4J`l$d0uP^*C5WSW-fLWF{dJ<O*>ur)xD||6$~Tnvz6?c1pb}F50vdWAny&?J{K!)^LTIPU"
    b"0)_@1lU-SK&o(LIa!g`jhtmgR<8PN*Q1FGIHJ74%7I^lpP0Vx=a~D`N-ycC{%^M^ys{e8~$@wR&%&c4gd+GC%ymiW6kk%qR`QeZX"
    b"rc)9?=&EUXWk+qhkM>a1Tj*obe|J3Y<ZHJ<0G`WelFpevBqgqf1+|v})lJdcutzd4mU0b4=|@=G6q764J{v=QsU)`z(<APQ$RLpe"
    b"DYPdknf{q{3h74wHR#{NJcc8;I;S?4uoV2$Z<+l+>n5In`2+2FaVk-OUQVUanS(~Yr{?3==NW0dJP();g=K&JUqwlmW~T^GtM6Ai"
    b"5HXjeaS5<+@!N*x8nAO$w#@z#(pm@V9gPmFQ<>coHO%_+z%%R!x1>NVR@tkY0@;6FR+ps6mDJJI*Iu;-PQX{LAIpd*cX3RDzq3b!"
    b"qqm1CSU3F@pf$%Dd8VlWNtbTf;H!{0WK(ij)Y^nLTR`GvkzbXu64f)@kFvM);gm(|;EdyQKHM`MIky3d!$wAt%+xL1VOo}7=3Yau"
    b"^o1ky^HMfDJr1|?4XqKN;;Ojf=8lRNs>1V~$h?9Tql8q$Z5XxiPu4M6yJU+F30LIv+tHj*C5%RZKX9A|eo^zx%zFl*a+Q8M=OQdi"
    b"*-Ed`k8pa`GI)iY5Whwx`n>6e>_o1%uvoa0Tr=kbxRh5Fh$G9_@IS_W5d%4-P5C!8h3!!q;#zJl+5mhvoXk<aRpNxp5Qm}Qpqb>&"
    b"DfEvnk<9&(>fFY{KWO){f$)iD&sp-z^KD9#D5O9!5soeqTGVKU!9$cu*IOBn7#m7iD{UFu0ED^~LANxGyn&BuD-?blr8=Yqajo=1"
    b"RAC6ShU9kVm#30y;KXiuB~&-)$+aprIH$>L9?F1@w7CF?P`Ve^(mq5xEWAHV0q@@<T7@VA>bm;&@8Ghr8oe38nGU1+`hI}TeR)ca"
    b"iYcS;H~r|S@Ad#f15)6OJw&1JgxkYDbaOrFVoo$!A`_L~8;;?ld>%w6DzQR~B95;#1{^vc3PsdmwfW}3O)04JKWoqoC7RMn-ssEO"
    b"jf=dGUtKds!7(+e%3-lhI(9Kx%tSDPWx-{G--X%at15sY;giDB2ujzZJ9jXO%|TiBZ7QH8ff&EhBi9qTZ_M^i-Sc|+31o-xV&h9U"
    b"coZq36M62WMOj7XyP9_&SNj)_TzPN5EYt`)fXGpJPnv4mx2#vthF9ADp!g|{E&oq=>==rY2;RIa##Z!w#z?u=(w%5cV4rtlQtV93"
    b"1DP;Z)<<t}Zms+FWdgfRWYGAOW;B5$Z18-a!!v5n0XJR^RKh)6=zc|UMCHyTis*1=AAU^}K=~4{Mi{Yl6)hk7oVqZGg>Vwt`7`!Q"
    b"ghfhvM@o*;f8gJ_;GQl2o2KgvYR&0K>-!G!gq_F%p+VC;1P;irTQn<(rqR!+f8?|DrEv_h1sTfmV3Y!HHLM+bTb6X$Ov04D4O{XN"
    b"2SO>*GJY&I?m4@(=>oa54Zxv{Jw&MT<6O7Be3FKwMAgiSf~j%<OyGAtNOKy9$s_y9;*f6+bQp=!MqJ_mvIvh}Zs&JI#H>#Yxh1<F"
    b"qXG9Bxn+wWD>pL;L{f6wdN}u)0U{UHGgUmJ_cJPmkeDRgW<oXnKJ$1coJB>&2pw<AZU9wvS@}P;b>mD@e`<A07kRUJxVmIsd{!SC"
    b"0#3DLD?7)dUT4m%9$`010ZcglbbbouXK3%jv*V@`UHBfC@nf(YO95w$_gk%l*%+A5CjsqwsHCN!o;2-Q1)jr`JFC-@nQ9L)OSt3u"
    b"hE!P|&8Uf_$U@gvygad@ItIdz8F`^8_o!QNM84QK>5|4LGSuNtu$MBDC-hlSOW?_X-?>u91QK@dG16;E<pH}E*!-BI4l28sY}>7R"
    b"V&5um3s$#BbJoB^7BKKUG;QTGp6Y3n(FJ1i6Y-g^(?BS@pPwzZK(nDD+LfZp3Wz$G+-$#v?V>uGCxnolZ%tbqRQBDHcwvhcr3Ti-"
    b"*y@HsU8FA~0v+peY6}on2ZlkFRjY94g5D(GLoH~pY=&^=hh-C!S-pbsMBAvT^u@xh+qw=Am!w*Cfze}{pesQew$uD}gPn&b)vZO{"
    b"#SEuHkhpqS#_ULw*XW4OQJwJJ+A`XP!fkNWQ3hLy6b1#liSC}p2Cwb*A4yI(S(!T$ANH0?rzM>kMqgx=dNQPrT0vn2I2*@rw<?a{"
    b"UEaTu|DaivoMmG)ueYYWAGz!_rO@ZX&23F+U?L9lqM~K_(f()u;<U!<hW-0R3d{sIY6eCilf`iq46~1TV4*F&6N#%M5Y9OyVYpg|"
    b"{J`2zkF#&$sFiAbaMVB{L9+9h8}KsWlQ`ejy-g76u}N!=r6@lNJjZEW5USm4pnOt|q*xi6X#?mhC^r`{dkYPvE%5gfS4j<^N{mHd"
    b"Wkaqf`XN0uD>GELaYC@xr>N>k;xP*vSxI|dV~!z$R;z+ITl^*EBtL+c^7ah8KRWTO9I5NK`5U#s-86O=>J2Cr@nH`Kpa!xM->n9f"
    b"A9%#f(_MV#EUg?>ms;P>^>KJ^>|zN5o$DA<t&}2xG;{jqW`h(w$gei(>1}KKh`g#30JVS>$Q+2&)%Z1J4=OMxl7%SFpg2=Uxj`ak"
    b"Pu0yQ>OEvt?TP$~R_$h(n2=eKiNVs)<Rm?_fDW*IIY!^5CMzTL-jU6dQp3&7a`G-QLXMB1Z~6X>MX~1dV+xvhk20495U@2@lT;^g"
    b"<0erzAREcE4?aN|`3HK&<LPTrk}mGGB=`3?bP@5Wb^CK4FtP-{O2iTUBU7&6YR+12N$z5PO*JWaHPebOS1mJ)uPpER3YD)k=|6Ib"
    b"FpFoP@Qb>3Vj1<nAW8m3Gd&1OL47s)I&a#@wRgm8QnwbM$^jG-dlqcy%?yp07q=y-qC2a9G61+G=eAHiwt_JmP_Pg^%2Qfxcq;3&"
    b"-qOc#XAtW;ANG_NbyTJ5!xV6r%9&2?&Gv7bojIRLU1~fp>zB+9FK@-FC<D@R8dJ=)hk`B89cYar=z}-w<+*civm}yO>OqS#xSyN@"
    b"CbQJ0<U}5>qHLIx`IdBcF>yx0`(J;dyjy>>_wqjqff&bl0M0({ig9XC{YTm+j4J8COox!BW=V)v*pdNvw+{2M#n3XQ?;#_vVG)g@"
    b"i(Xt*8}|FmcEF{6tfcr&L`oiMR-c11$NyFK-~Lp?i=?%DAuo}6LV$10nPLpnf)=mqpQ?+^9Rsnq_ZsUcrcWupXp5&1HWBa{a)?Ja"
    b"eDd*}=7J((hhxy~Sx#7hatrFlB{wS|P4=k5T3(N2QJZez4YIsMWF4k-s1yp;w_AO;$0P}#Pb0(<K^@LlGD<J3REM8(r<Z;^EJyZ("
    b"5<gO|f_GVi00Ld^kg3(S!%wq^0IixW{BHjC`w3N!e}ExNb*(SJfQE-)hD@#2_JNjXs=Qvd9)crW`&vB%wmVH2T$N<++W@N|QXy(z"
    b"UP4%dl93N4Z5L=|R`y|d2e}k7o1{ojRFQu;-74vYcA0C~sWgCZLyYnzcvD8r2Rq;i+&~jPwY!e^5{n0$e2;%4lwI*{7u)Q8-X?~|"
    b"d{AFT-r*_!Ln{|Ed=8h;+nsUHr!kQiHABcP$r%PIj9|ioFdu>(W@@ESY<4CbR)k1wOB-j-NyHQ&%{lT>EMB3U&n(1tHp-+~ujk5;"
    b"s98aChQ`T%F^^+hLL`N1CQ&ms>bGN`N}xJ9Teos3IlP?aMu-G^S>>cgGuW<o-<1Q1%Sy5;q4U_0BB@)seQz!*Lt^S164&ZnBG_Cl"
    b"Vb0W4<!yu74;Bg(OK}S&<v!j9JSvS%j|Egl<45wFB@D`>ILFOUCY5Re<}InZpiT^8X=XS`miL)Y2FW@j+;0BiBv|SgPLL5p_pvK("
    b"V%=t_IQVS@&6<_Tdoe{}rs8v{hzKn#_AFFKs)LfB4muF*q-u?QbkK5dBDZt$4V6Z^{t}dsFtk^TcG8T3jkc8}_PEKi0m$PvoY~}h"
    b"+AcG`;lFo<yZ2K>Ya%r!ymNmVYeDJhIR;<SrKMc>?ks8xpL%q(ShAD)n-v-!-NxU%dVMHB7hPhJv8Ft3s#8v&2Wswcz$1-1J$2!="
    b"m(+`9j^xEjve<I$h6ii5o(Pd)vV^em1_Aum<2>iVpBcem5QSy_R@$s4;M-syD+!*+dH<8903-OoLw+)=^|0H+As|iEXwHE*Q>P`?"
    b"Dtc9U@VT2&(6^co_(kDXD)F+y9T&Ofb^u8}ie%V=bi6Wh;ivB`a5A&mJTJ8zX8<qn)K{ZAhr<~>gl|(h#p1g4@G1FpjB~wzOICoI"
    b"Q3pX$0l}Xr)7X(K6E{4=jFcnS(#*qJ%!SS<L^PeI^Y}o;p-uSe=%?;mm&|0OGE`xlf(#OBbaBS@6xh|o>kUL^{v%G>y6f#KVthdG"
    b"B2V(%@<At2TsT$$q<6gf8gjUUFJhIXld6{%t@7a%Kk3=>#`84B1?%#$s<mmXQz@}uTEn4r<OVwX^M2<_eq$n){btoABa)*815gNs"
    b"wQKF){Jh>EoaQZ)tGA;Tk&44`GMV0gb?IM0e@8B{?4VvmH5AI`Wel3&xVw*Cq3=SvVu$0pU=u`;2qetcj?`L#bg5kykUziXFOs|4"
    b"5E_XEb@WS-V{%jqde}m6^@+<j7aS;{Ib$uF;nqw`1?qxfwd@qGkvRMsfP<NbPS^I#14ejf{*bk8F?k~=I)WCO-#U3o0=P=9e=SJx"
    b"D`SaK-lAFUg~po_RpS6u4qf4Ymj|o`>9PHr9lRlX0&EHefl1pe617ej326sCCpcBWEKO69LE*d62oe_UX9oNSg}xphjh>6RxheYc"
    b"fyeRxe=(HPd9hQurJRM?!eqUWL-LC#3(X0Etu^3>RT5_dYh9@@)v%4%yc)DVsDx4wM$u3^D_LI-`5o=$MO}^`MF0?WixJ!pC-!Sn"
    b"6&{up<5cOS6qQWLFIH|m(6T&?PYcMQ)s_y&armRss_fHXB4*1Ef^VO4x)rM$xiePKY!x#8H=la5FW4GEy!-pnZyxyqoMoF3T!hGa"
    b"M|&W3s41G4E_hhBa!AEbn?X`3d`77uZh#ak^#7*Mr4QL5A%}aj(gRt9^=h$bzO41%4Z*Ml#l6+Bjl;22muh^{(}DBJQtp-d8=oby"
    b"$2V+C-pV^%GX;=MQ_VUVW`AIHUvlp!Bf%G=AV6nCw7D&r3<5@O4**?9z5Zyk_vN!|Lmp>DteKF=SJu32x741MUXlM}VOESL35yeO"
    b"eL+hxh2#<)=W;P}yoBlpDQxf7r99~fYDbT&Kv4z#1yx5r?0cF63#2i7`t4TwkI>zr`-4wLRht{tRQRR_8HGxQ??!fG5m7oZhi{_d"
    b"!dcnc+iPe|BM1nX|FmeJzD>}I3+PPrenE!p7VwOdS-a*&lDA*qD|K_uTW0!d?F{01i%yFRS}jV<_0jxjhCjdzAA@lMVtz88P8M<("
    b"aNH}YY=sAh+tk`m=}XrMf_CDwU}aMIlm508yv_5y!byGvAf3wu53WV}3KW5eY*9he(6Xib0aW=d!*eIV(Dn|qG>7?(<rg<Y4bm%Z"
    b"(ejq;$|j~sqmWzGU{67da=?BT%I+C=<p?VWsQN*YMq|2H)lf@?_RCcw052yyqGxryapRG0v$TbALHO;95)Zdo@BsPJ!w`)4<pcWQ"
    b"qu057{2jygnaly^G-89wp!->XuIN&Q?ND2pylN>3MW7(o7ri1PBNSI+cN2y^xI~z`ouVBQqAK<iFg_gVRzno7>BJMlPsh;oS^2y9"
    b"v`T1e6T<827__&!vG9Z?9LTM<sj23|N#}?R$s)|D+$Fe<@i`O;`MxJBgobF>CR!iK_2CD0t6Ic-nyU+BE+0kxI(v94(>QRQ^4V&R"
    b";V0W)yX@94&Bh$oi<)Q6_{jd-ZjVwp(QU#B7vvg%`QDZVzo6*&s@a7c(4&kMe*q$g@8z;Uw-=21sPRa35?QQZTk5_8vntH%gx(sZ"
    b")s4*ga}U@8PQm0TeW>+>Am%)_hUvB7Jx{JuiE=5mU2v^)z-UzoG@2W1aJ|RGdG%U&RS@#j5m8qXJm!c?R5Xi?isdK5ZM%r#BM#XJ"
    b"Y}fpU$KYopG%7xQCU+~wu>F4x^T9v|crhyS30EHn1cT=%fVd<2xvm$s8~0yDt`%k~9Oa7l6U2qCrvTm$Rty@8bC=eVA#@;)Fv5JY"
    b"(g7{Q$EF*S=ydk+E>lamJ4hnzrt)BAvW`498p$8Mp2gL(375b6f6QlZntwHhtE!F5RF7z8M<UVAU$$*g6_yRkXIyI54uj-Wnb`%("
    b"Lf=SVVo1|vgix%-m`5QA6<P>Rk`BL&WV#-6nabFq=Yxdk9=?_(Q%m&QXW{jQGSa2H<YVvACnIT6!>Gpjv<iA9a?Z^8$=apVbVkO-"
    b"xndaPPRma1%??z>%7ya8w3QF?nzGUB;-MHlb%_jA1=vEr>}zDh=OeMOG;&NQ$B{kq$@eU0_g*M~^h0DEXFU;7a*VInJZOn}QTcRk"
    b"#V2A?ipb7Zt792`#olb4Q2AK*c%airhJC#oPMciT3R%>i4{#2lZe#l>g*z$IadsScQBtd>xo554i9jP68tl7l&RxE}E|sicP&@#@"
    b"N%lAV+>DZ@L?#;{Vt7d$bfE@i^Bt<w^p=#zGMWn+B_Ih~+FcEgV>C?7zBsEDJV<W&9<e6Nt-Q8_Y7V7~BmuUUK2VYtTm|Hb6aL=-"
    b"hcR;Y+M7)FKd(l4lWeaRdkDP?Po?rq=N@S&Cji7ER>kfPn1r7}?xc{p`u4QhuT42EjFYS26*RJyQt^MtT<P&|nW`8vk8!gJ-B7eG"
    b"-Iht=YWZN8sKScd^e>BH=<Hc6y=0CotT6pf_I**^n8<YgxBc<7POaM102(7Dv>_4MfLc)qq&Y?=sn%&cUbI>sy|Fjz$_ycDK+X+C"
    b"ZXYV}h$HM{y_Rh5jK;S6bz$R?>6_#zlX|i^&DDtn_*9pIHpTw`n3&9;=h*xWvxZ=Bv8tqA#LC*8J1hS)vM&D9Ua=Z7e&L%?zt=@6"
    b"{(Rv-^|jTt&~S0!kD-QEYSK6_hBb~EC@}r_T1R|84zN$}*nZ}@d|#|rd_2{3wN|~>ij<tm1%@FOz8%vxFUb$ZOW9<+@hTBq99LYz"
    b"xA2N`nmwVpU2-^hDxQxZnm~p;%20ce5FK^XTOcl`K>waf`MIz2J=eXoD2d=ah6?cs<+jjRB4OWv3>Dm;{}D)NR&bBN6Ni<njffK0"
    b"oYtw`>UjjR4a4pllhG2{N&NcG7^rpS_8$01k2_WZQN*9RD>SHMt>!f(CYsF3F*!SbMHw5gVptG*IBs$t9*=eC`Bt2@vnE+Y1pEQ;"
    b"#s-Qj(GE&O6nQfc=$HFP;YG`+D*j`ybazS_8wUkfO<9dhNfDJ2La<ht2hG$%Y@s?U&NE(RaV=z;$4>)W5<=_W{K{sws&5h}?f&o+"
    b"cB#8@!kszh6+gX`(fJ{b%qjdR4U$43{@#x06;5l2SUS8H+uki|Lq==Y^G7$q1BAg7vL-d?OKKfO1GFp!veIVOVJI9Ijc+8obL`{%"
    b"%<vBy-+ajcPH(3pXGL^?15=c3AGTj!`UpbmAvC_DwX960!lHS@;Z-J=MBo0v2U`5tJdi=cR@r_ZdtLxp676TWE)N1}2#g0}-9@4p"
    b"b+-u2m#%~Oe?>kn`WMO|Tx5QvQ<P~|@wKJ10Uj6A#0GMTLQ3ouB%~pk@-jHSY3u*peCxNfUkDh$$(dB>vUBe^Z6*!ks9z(;76F7h"
    b"Kva1^r@~oHy~EaAv++bIQ*%WDzVTs}<8(ln=s$;^8$1xk&3CzsmNc@^@PtRn(%azRU+nA1@iWb^nz13wc=OIS@jf19<R%cps68&g"
    b"Vl4!=*n{K^oYGVLYp5=6(u#lXAt}iRR-O9IX8$t7$iLTxL^-Q=qfe6&e~u$+RH1zgsWC2);kM0p>hXCdaCZX?*cZ{+l3(v%%2Ci1"
    b"cUJn>b$m<=O-|SopwEToKSD${Y+k)np<2VvSvuW{8yH!%#W+08_XUPcimYuDX{6c^twQj8@~%zE(Uyz@+xn`%Ly1}o`hU+HGSIiK"
    b"CqJUA9E}vMAbP2Mg+a_X*7$e~Xl;cvf*J2zU&}Du$oCS>kjOkwtur*mAla=ce2>Ec%-229gakn!C)!3zIw5>J4TBPA?iStQ;@whL"
    b"sRc8?Orc(SxWD0gn5gKr7iAsk@REF^&maVccnKNAjKb0;g>JWpXvOjd=0QF9kz7eW<<jX8r>(eFhTw{WhoRtZ*2|L^$wl=0Funua"
    b"#wYLv#Gzu6i4KdPDW49CNZxIPcEy))!}Fy0`JU9gE`DZ4Y(EalDoDx8CBa)yS1!)H*Pu#^D>QYB0lO@-(WHgx<uWb(d(B{{&aBc7"
    b"MU7SK!NxCb+1QU*n76(*;c#DzsfZ_qxR)Q0idzux!iQ?EA9PIoV4{6yQ5YWGsgW@sfK!T4XcI7Dl&@Xvj<6YYf&wlSfuG`8Iq$};"
    b"VHEB>57Yhki;8x@^i_uG=W*oC!lmx;jzP%9i;boC5x1X)FRm_`HxtNyyCAS8^La>yRAPRBtUq-_JRQko0Ni+v5SklcdRw^XzG+Nx"
    b"#k^;L{8`YExITmT66)a)UgkLMt$`yvn>$k&yorwI9xLq=|1|FS6`!c&x%8;Swa>Q`-3o=bklCQq^}iX+`>ytHgGhc8YU*DKdiT23"
    b"2?oa*!*@}tRtfg5&0kF>E1V-wgL6<faL!=MlobjTy8cSExpuv^;*BFXJpsmLvGBT`2Ws=by>Uhv(|1FV#Pn6f89`T;eV<*S&Bo@0"
    b"vDtnZRHp+7!(9OaV@(5rgH3qyCO{_a2nZ*@G_jkg#jXvUie`;AZ??R9(x&W{FKzk9-tnOTbIk*%p}jd$pKidiWI}uj-JYEb2q6tq"
    b"{ZhKrKIZpF;D1jtVzz<!Z7n{L%czHbF=X=)x8rZxr%fyooDt6jNr-uCW{TFAT;=m)9v<_J`yf<0mwy&a8Y70$;|wK&-+PrcPq9ft"
    b"5D6)WoZ2;bRsr83y7-TGTZEA&?}h@RjR=vy_WPq}4@CE9zO6a3T@v>$#78{4W&8e1)mAwN+xPf*SHa=`pyI)CH)%EB4*i#Ep_Y>~"
    b"`-D!bY!oe^m40U#)|w3-4iZ@N<$rE)IpVX4XN~MAl{e69XLEi0J2_O1V<$}<4daDkrh0|^AOA^XOiq&Etr^z0FrCabWv^K|gz438"
    b"TWyE%ApmVY-tEy&L)qhn9HfE?ruR+^R=A%j_0zD37Pa<O<Z(TN@UMgx-&D1H==cR}_CKwH`m0LLf_e@lv!L+LZW=-j{qIeDP<645"
    b"9g0zhQ~u(v<QQec+-H+3Qg@f(4T1kdN1`z~+;^}}X9Pxr*q>b#WL<bSvWWy!^G5n|rKcy_ntn%6uZw8xy>_QhLd4d0_YQg)Z0c<q"
    b"Kju7L9+l?`ddCNZmMc)3WSA92E>RVQ4j~{yg>33`U5@Z4{kOaFy{bAyEJQu%R><8qiwtkav&Nxy$^8I{H2_rO8!lPe-*#y=d<^6G"
    b")8M_(R6Hu^$YiwJj(pTqHwaWa%5<>~nl8V*RLh*jGx{`RA*aAUl7c4!*^)-=9@p8P?c7qK^Db|=4`$`zc9#rZd9>%raqD!WWZbOo"
    b"HMZ!k4O#TTOYBAmN?nut9>rO;nAmR{3{)LL2x8oCA%-Ey^2p|vw1n-RaDsH~=^fJ+WXQl8^yF4OI!s&O7|uD?2NJY;-{!P_C)a_5"
    b"W@89oDDa0uFPM!tI)Sb+$<594e87bV02x$Fzudk|4D1W>+jSc%WE;C?nRw<M?Pm_7`i2bXjYF4*$LzX$Mdf5cnYYa+fPA5%v<A}P"
    b"TybDj2nX}^?<O0#yD$S2_QuO@&ZI^=NvZSt((%v4eT`2Kpuc6NVxTg8$E2vdJ0)_T9ZX2VoOFifS!s%Z=n;d=BUhdt8_c>hr)g9i"
    b"R8OkNodS9uFoG5owb`Cgb$hJO*Vg|a4tJ}67)3&}f^VuEPXYqscp;oFalTCW0G-c2`#^&&vWNz2m#3yw(=1o;I5U3u-?)?vsUTh<"
    b"6oY4&iz3dI<<OJ5%sWnEh}YEYG8Z+8P65ajL$o<GQk(ntgZ3S}lGun@ggc5!8~dkguuu9~iXT`*uo_Q?$E|?hC9HT;E|744f64_R"
    b"(hyzr^z6T{rTaSoqhN6BR!`~+>)_`Ar8q9WJ>ok;X-tUpV3+_s;_jBHRN6i8r!(N=9IoTJtiET%XqS~Q_Jz|H%%;|wrWC*XiP36J"
    b"ers7s?Ki)YT{*zpg2tE5%E&`+tzL(5k)Hbn0Ux+y6^+vrUNfVXCblqzDY=BRhQ(lIALKp8t5VW}T!qieEw}npI`k%mLS-sa6YETr"
    b"o=k0r$mF+N`L8zYZl#N`TiD_b*Y-&mOR~s~6^--|gbO=$UU_-=Rm=agV*KeI(L0KS`0w^sRu@9a;HH=k^bt#2Kf!<HcOTeDBz4Oo"
    b"@8hkyLX$lQ?hUct0qFGnBDKb+Xw4cc7VA(Zuna||;ZC9e@6=!p>Nalhs8VgspMkSg@+YU5qaI+pG1-F^yfBM3%Is^E-AZ}ItQBKU"
    b"<fwiSo-fvO88rsUS8Ql~Gue0PzO8SfoW~XU7J;QVr?6J)d`2`l7{VdJG=CGx(eE!B6W}<tKHI&YjlFia=ayJdLd>pC`%Rlbs;1$2"
    b"K{RJQt!m9~uC-?^v|D4A3M{K1!f|-d&?}0*P`iR5W18UyQHz-pU}m_QOz{EZH|0UpARw&yh~ST`tzfLD4}Y`DUB9PC(r%grBm|G="
    b"F6HLN)slQ}?Y0Culn{Z**i_bX)wdu+9Lnvxp(g?Vp^-fk?CjK=$g2jfN!PtNNG;D<IAAnsO`JxUzm{f_7;IcUSXLVTW?ZOTw<CIn"
    b"Z}1qXg6~kOy=N6jxaR*Jf;XI(uHO8(oKiMmq@A5mrR`hwjow<o)Ptve<N|P2d0_QFg5X8OKOzzGE^E0lL$f%9FGqkja;v{h9U#E6"
    b"b%)dVeTxQ7@E5g^3n3^pO3!T8G(X@wQ1{#Eca_#hek4ToFLE2OfnGa2Tt*b#DOPfbyudb9-z8X6M*}vYSE}6#wD=DoNwbo&m<VPU"
    b"wVIw1*R@|*yLDK$)TCb#8)kT2$w0KKvZ0M#5>lk_txZrKETQcR_+!Q<-))teH+O@!nU6KxoMo)nkqu%N3}3C+_DcPLWK>Plj-^kk"
    b"@ZT79Y)<5!qDWY~&h|Dh2PcwYwOBHIgq8l2+uZ(^*%%!%1dt7$9^p;e-3!dYy)iyRt^SLOzyVP`mcjxlFYK?tM`00mHaS#H+?H4I"
    b"bkLneQ3HLHi7vfG@}lJ~&!D+xRP;#C-Iw2C90w|Yg=siKr<*iW6%WMM8~&(<`q*Kzw4BtE9Xo%-9%&P>a)DAk1g&8nq8|He0+Lvw"
    b"9UbhZlOI!U8;aumCe5CXLQjY1sE)b6fy{k!vK#hqVWUQ!h-XSJWrIlQc5uM4$H80UTi0E&tz|!{AQZs-rG_#{;^lj!4j_<=_+G^7"
    b"pP&G$KwTc;70id0_+%3Lc>3bL#y({%Sq~9!4do)H4bPiO!b*kYm*Q@S0<hX5vX2;PGs7bFdh*`u*^Fu>f_(ZTHA8D5pg2y;yRPX^"
    b"wtozo9uRAej%l*rj0vF`F>GL0SGJX_3K>hX$@>dpz#pM&xeL>js@xaBDSALpGpws@$ue$&{t%}>#uco%do1kW(h~tNcCCb7kb8Yl"
    b"ot~+I!W_mD2EK6*??Crui?jOmf?#%xhi~o5aK>6ijufe}Vsg$_Tf#g@lGvC?oRR-elei8TXLT>k!yU|)ns!48Of&HDI{=TUjn?S!"
    b"wkFOo8Ce$9g+siWb3p}}{VR5Car$LqkOvAPd47ATM&l?o&)89M|Jq>|&0`7p-kDX@wMN@@%BpF?{;Q{L8DW7>VW$!#2LNG1oJz;#"
    b"=>ft!?QeL6F0BNo?_jV_Qs~pCcAU7SRf?+x*#KNfrcK^RDL$H{)JwxxwuVy?2=EEZM7^IEgD!vAs!FUcorvUqnB1QTtd*OFPqsBC"
    b"rXQ|SLrVS$TY?*!j}-)p0a1c&Lhqpl0man%@5sTxm)GA62i!&rzJVwIG4Kg>9E@bB{(J1(ZlZsXnIp~<?;-vpIz%!37UuXH<wvIt"
    b"GrlmlC~aJvva$2{6q=Cstt9F4L7OV7kL3TKiTa8mmQCVH!B0_tWr|Xkvd#=*^*lh+u*MmR{_#aXMJT`10s4`V?u6?(CKf6eeAmcU"
    b"h*IDuHHgQ6*@Py!yvEvQxr-g%{cdA_3i)*>W?!{M)X}-N3MtWx>)AD)yJPes?noN#9@7ATaxWi9yR5U&mlG1lR)?HI*ZZiCY0iqy"
    b"RtdNO#skW5gnOoa#RS}Vt<04dmd2lUjv7;@a5LWl>G1OtUwp!7vP033%^KrA&mCo;&#!_3(mth5!(i(+j=z89asYgelVdtgH0V-U"
    b"u%H3`vcrsSCh6+wF;@Mr!r`IudzB%6F<#D){DDk_S!Nd9Gx%r?3VC-zAQk0^7CV|k>5WWS{+2jklclCL7=wf@&C`I8^kWqewd9qx"
    b"Hm5lm9$(_$9F!_kcaeI6NiotXb|jY;=*H;%3`z%j>Du`kKsspNMv3vtIZJ35j>Ot0YilEGOLq3cKE34z(VE)x(;qmZzCc+T*-HnM"
    b"EL}3=!P0Zhpq8A1p0iT)@08;T;ab|_bDQa**3NKZ)^1yp!K>#s3Dii8c`TodEx7x<>rFL!#prQZR5whOfA3k7UB=?M=koI=rB_L|"
    b"TnFMdxM`hOi3bw%z4U>QM%Rk$5-9}YX|+L&MGs-osFf^F*+%6=ynxRmXUYw3CIfQgNB+{ykpF~NFmaYomA4dP$CHut8@tmr9}3n{"
    b"bTIw@?>N-=2HdLxYPhESWAUo5ie`zd*+Ukesj<DKjtgEFsA~L?bP{`I&jis`Bkz79k)HW}%P-4(KH+~oQqkL2TU1tR7}m9Gq=!ph"
    b"7|Cf$-wSQs71T}&jgB(khE&U$y^6i<X>O-E6o(=E*-ll9R{fUB%bt?ZJwt@UEB7fevLDuzfvP?4k(i@tv%r$<*!s^gk)TfLpdHgi"
    b">AT!_PHZK%T?P}>hvRJf0rbdkG!Bq=V1P1YI`n1Z0yn%m4g6_RC2Bj>G%7U~*A@AmT>qwGE^5u_vZtA8IO3>$F6s}YLUj|k9!b=n"
    b"WZ&J(C;hLuUHpj&wMb!-JD-@U9=~!O;;JSc2^%zd@{==Z7gKoTX-zL3z^~B(cZ(%0q;3+ZDwta3;4AGKj_{Nq0Torycw4e2!pFkS"
    b"V+X_bfCx5e^S-M(TO|P1d${Z@MUU;Zq)YzB+aHhMQW7?^7dFBVH8sMyz7fQ5WhmBYUDBBMWYAD{^&{88S>2kTc&U9skG;`g;zMk2"
    b"bd*t4(wbm`l-^=ypZOWsuqp$l({`72w4H&LCzN9d`C!y$3>V+Td-$3?q**9oULdb>yY^EVaLqWLaemDNn;~!JgRO|@2N*<yZV*IB"
    b"8>5Jh7lx5{QN6pZGBOC)k6x4@wq#kgYzNiCy=S2~d$gx(tZOKKSL--`MWYp<E$QKa@I&ndVTS-Z-!P)urv<ZtVq)nRHv^&4p+*f*"
    b";-_htxoeY?UeYk%bRSTA64iYmAY`iyhY+Z9At#^kdGK=<u4O=o_y-VEbnzw^kWCR<>so`}7-ZOzQR}f2drW7F6mC+KzCkh6=O}W5"
    b"oQLW2+fhf#4@hDvP9<K9l}165v{8a=JuLsV{05J-9>)j^TB_=A1@T5KAuZSJ6R&DKTqKV7yiX_QR&$bI&<1aqi&TfaO5Mkje979)"
    b"mgalr)hIkie+FTc?W0R>(eY)S20XR~vU+u!xnrO7ddK2^A08s%(J*z2Za8!|Xdg{>QCGEL`Az&QLi9YXp9gnTO-!$=@q7-IM_@4J"
    b"kOuSRt6q~0mGs8K?pDJ?S+=qtaiD8UL@1ETkb<-#7nhoS9$4iH;nqz)$*IDVp)T0`Qb_K>RZr%K5vew$1hqZ4-3M}X?x_V5Q|Lb!"
    b"pxpCYZR<T{ka`!4AtpDPa9T%_s>shE3HXaY`fNddD@J*)b}84V3k#;&uVD$D{im&TEVrSYt};R59ni?AX<&XLkP&Wj-l~IRFYs+Z"
    b"zyice6Q;JuyufJN;|gn{9{h^uL(g0ae`upO#>yY*!)el+95#Pl)71PK_0dg$`DXi{r=02r-zbOb-)qtpzuDXjFG9Hle&l-A;#bZF"
    b"`g=KuP%T(4X<O<}c--6=_8BsFsPGYctaDe><LH*mJJFCwV@20%TO(Mn0<QL`FK{cO^$xP_L3~3*8MbJ$HngYn=86R4&^V^s2ceD*"
    b"*f9=5aq8sZ8}bIsXB=ni^W(NGzD)a4)zxp3lj*-*r(UX(A~~v_zIgQ>xvOXJ;H+vAkkZjXYCG5&(O}+iRg#zW3N!u}obDS<rPp8R"
    b"7pL@5JTBG6!Vb?wD(5NgRKero6=;cIgC@B|fwk^&g#gjTh2L3<s{^?_GD1bD(&Q2X{)=_w2Q*_XypoRqHM&%%)-U<ap!M0JPnP2#"
    b"(wUlrV92sg?pdVG*Q{(N)wQg<0XwhAq*H0W80IY)@q@D5rZjJCy?!P$JUjxNKn!kj3^4ANcWy!|=VPDjk=Om+9i%tOp%4`+&0^Z$"
    b"<+EhES^Y2_-i`mcFcluYlW6BsB{-*o9ADXqi!DDFOq&dvDK4FXfJmC{v;kOM2iL55#zcvf`<@8SeNB;~o-(0d$DialQAQ1ePb@XR"
    b"s{h{vju?7rvm1nA6V+@k5rOG%5bZhfpLWV6DVxTk=wr>*+9_bRv>5^GdpUbwK;q;N@lbeLTmlZ?1g9y_E}ndcAgI=C6`#i%7w=rg"
    b"P&%59ygMTYeEH_J5|m+;jF}_1grle8+{A{v(f?b|9N%Y4!z+bKgCr5v;FAEPA4*BzwL6jkj=*l|xCtn)x;$*T@iJl>)LfyHDu}!y"
    b"BB~qU14NM^Fea&TSn2y=`GJmGP(O}28P?@=m{I2bapR>86Adg0LpZb-X32`NCJH8ra^l;i#$w{;hf~!Fp|<lR>Iu5p(*CR%Fx#g8"
    b"9TgwW>&QP?Rt+sZ6H!LT(TH5qrAm_8G4)a?Oy!5GVMP^0<X1tX%%qZF^Iq=j3R=FgyB8;}#4EQ6EQCRpYjBf)xLq2^BVC|ORrG}7"
    b"w!d^27qAvOhaeF)*mVC98<)WbJ>%$yL!f@b2Vd8}FRSE7o`}*@XD?|{SkWOuREvR&JJiMlsT6w!IFn@H<d9%fq2O@cndTiuen+8v"
    b"_;fd^?qj2ipKh_6qU0L=1EABg5j9}eXq-B)O0#9i#7;MCJrAS!TWCA?Dd<~$>C4G?N1pEPO~_(#>*jwXmzmLk=WFQYt{FHa$WP;G"
    b"mMZjP-5hu>u)W{kxcLLAo+l1)`ZQL>0yz;gg9jM}`IjUeEQ!0xZ?k@N`^kNF!gqbh`^k;Uq6VdQULkPBItjTSodbuPt>y#qyYmah"
    b"ojKXINGA)Efo$Ky_qF%45)n&vxE~jy_{mm4gV%O+SP!Jz1G3E7VJ`R)bm+}>0LvS0@{ig=P%IkVnYmLx!ID&DPR^AAL2-04x=DIh"
    b"mFMCp0waSafe<=Xtd1Xs%Tn;N8YUac*wo7mNpjdHL6yADcVAw%W~nGP=gQIly)LB`*AC&5rZ)!D<=XeCnZ~IBhDp=w1p#w19FCW`"
    b"RQ1}GGPN8x2)@{C@V*zv)6#4`5d;_B?XM0RJt3IExNQEnp<38e-g=qV=Zg8yBAW4??+|Q}x_yWX@7~;?ni@I}<gmW}Zy{LDGt)}n"
    b"apU_FWYQm9(aj4zpya&&4SS=cCp=B8I(dDB6x|`XBC9D=k0$TJ-6TxZ2lf{$i_CzfRxX7?F&M+`41>zya&Wwx<}?veE5?;S43HTV"
    b"#^%Z!(^*W-xw8EV+%^Jk#^hB(3t_Xy`PCvbg0#22@kELiOPDsFrzpjo+&+|9>qkp<kQwIltPcN)OO=bLlGh9_?10@qhr;U<0AE{n"
    b"wtE!5dmRsE;nzjLKLRxv#SAAmblF#$s#8snS1v2J)(%OSYUuqgw21B1YFeNuVJRhZenx#o>VtWQAYX7jdB-V9RNd~GX4&4+DUv)-"
    b"y{434`y`}J_Qk5XaPAR$W5wxBR1VVL?4WQ^C^}<nj>;_wj+({Y0@|sZSSFnd?RNQG7Cj1icvxAG82P-YZnyuuxZ9Q%KaGrL+)}IR"
    b"xRQ>u{A7%Br0feWwMg{HFQGWO2X%!iD4B$N&*T6Ws!qm5;2{2o|BCrzJLQi(v;H!HI3id*Y&>28yM1c-mn8Cnh}a}+$@+vMK*b?+"
    b"y{o9$uJh|=KWuY$`~U;?4UNk(Z@;Z&+y(uEU0x2yGj+~^{k?_Tri*@?maJUJC}gpe21|Bn>B_uiBg<*v@>j2TZdX)2kTSe0b!+r_"
    b";h$XFEd5?!0(vk&F4%@dVd>?Yz}KOj%qU)XadhOB8jn7Ax<25d5Y8e7DFgKz`|thjICZRD5LBqcsvnj-5Er4y1|S2zQ1of)U|&<G"
    b"RDjbm)eh{my&}LDC<J7MT0mDiq%4oHh1+Z)m3010fGg`@Mj^Fx`p%h&GIJhv1~GM=9<3bBtM8XfBe#-0(WHx{9;BBOC}8RaZ;2eF"
    b"-pQiBx8H>ghdMJ#@j*fCYEKylIS3*8XDN{R;;nItl448Dbs!{Yl!w+aHg$M{VmhB1550^ssidvXI_{a)&OYQHi5EXT*kIvdAoq7-"
    b"Xyig`f~X$u6wKPLM`9pZdi&(T;;Uqy=N;2>RtOF)rVC0wg>A`lDw5o?)9)+lA%J~WiHv342ZT$-%4>4wdqJn?_~~R#2?+EE7IDB@"
    b"%<n?A%det5Ye*KZt}RtY(ItU6X;^|%x{~s5v?EqpdTcyHsN3ZiH-A&&GwY%kAyRabvM{5V-s#`t!280ll$#`z)8orAinGDHDIqoM"
    b"3=ievDc@klsrTLYf_CljV+T(Zt&|!Q@7&}rZ63ZK#{h%K{ka2}NM;4Q+h8f9u3NSQa`7*Z!qN{MOEwm)@|WJi%YWnJGbEyq1fw*2"
    b"0NNgMA_2mSo+Q*W0H@DH=fNxdPMmhDQ3ZhyUlwx0HuvwUoB47((5a;qd(Av?h+fYobIsE9;xvBC5l+CJQJ3E~&>*wpfzNmLcM10M"
    b"X~dq`IfKz=F9t9;N|zm}rXKo^9|%+^dy*d<K|?@|)sE5mukL-b1%Fh>#w{(iKmGn-R_I1Sm~@hc*5`3jVDfxHS#(M&*)@MTZXFBd"
    b"A4EkyLb&`S3hUuOLc1X##C8){CA4_O*xxbcugtm?6KDtIfs^{6+bdIbX+TClDn4B$4c5Wq{-4O8ys?*qT+=&yF&y!Owg8V_%}U`p"
    b"Wbdts)tdX7KDjmDLOZHZ9vwE#mR%D2&D>bd>3{x05Bo&>cwj>6OfYbx@O9m!>{?`Gu8hzBP;71H)EwtXPm(?4uj7qr?S@dHs9vkY"
    b"a#=H-w(?qb5v9xnR}4p}xr?Mi<u?d~RL-3T%!P8+LX0zaZgxq#ja!W-i$|H(Vc8__MszKcTLpzsxS7MAZa-chC11*z8Q=d-`M%BV"
    b"T#1ifb$QS*ZY!EHwXjxJlESMKggvm;ymZrEh>uo%LrQzmOb{jy>r}5~IpVaK(tHFtUKYn6Yrr0D668edqp3Fq+bt$u$X^+%sS;qT"
    b"CeyqYy*%c6Yb|qlM+XCQpWn{MC|Cw!j!3fSFWi(Kw<sRaNA3e>MpLtTusFpF6M=n595I=?tc0}JN2!F2ki)6fv|b+wEnzCoCx)l}"
    b"J0Xy~BJz^#R;%-E^G+-FOZ(x>Q1F_b=v&Gi5XpRIgvoS%I!PZ8VwlSRDa3Uyeo66c5&=MoxE`*t?<}E18?7iV4mRlFv(0;dEI&zE"
    b"=5Qj__0;E)T+f9^T%dmWHJ>aGftpHD!fZ#IK0M|79fU<fHrpv0iE?8nOlC`MwC!nT8zN26@jUTJdSAlZB92G(UXJQL6|w3an^N@s"
    b"rVrRQyoXi#r|6>}$hT#L3L8IL^-FcWl+jN7G&x$6TEv8aVd@{C*|tkHacS-0hzAI--%l~Kz;H)g+(@9mV2cfuM?Ea!r8e}jg$oUq"
    b"kN6(Q*TC7)0aS#L^o@$MUd2EO_aFhS?U4h51&z99);m?j<)fizRKK+rHW}UDMimn)YjN#QbY*>mR}#tmV-qNoXzGQ7hA=;l-xzaS"
    b"J&jgq<NLJP+H)`z7lBgUkJ$WBf-)=<Nu1AW$i)M+0vZh{=~O-vPB?d;kxB2Y4I%+$(S)`O67L~n*T7d5{QA9}R-LDMFAV^a=PkBd"
    b"9rT|HD!B#5X|0>xJYBo4f9w*wwx0-qGI}$8v-5q4&EGb;PN15_x??OOhP`!|1L)nj!;J!MYeRWz{R|YqT1G3>D!qg<pzv^WTSr?S"
    b"qVEmoZUqz`ucW$5IJmh;hvB9Qjd7+~I7Z27oG-G}1h7mu4nMGOcq!c=)H~xUsc@Kj*(~NxxsQBsUWhmVb>C5}gyJ{^qV|XT$C@j^"
    b"Z|hGBLNMt5f4iN2Xvu?Gm{?r`Czx%kYMSzX?pk7&+71*6dSyylXjy}L`25;s);cKOtxz}v`{2$8QheP%;P?cLsQn@Peeg|=d4~fx"
    b"0p>UOIgtf17C|yZ%@pGo8{)l*plsQ~+v0;%TX*xG&L%jof&0Ecr{fJiucxKQ&FG*M^JHpkMK$@<Rkcz-7UTG0UsSh8c4)ag#;F9S"
    b"HOF797G|TaXVLh+o{YQ^^ZXa3V4^GQl-oM)Fg$!`@*{KcR(cLNrvC%dL;v=a&iQ}m{zha_o|zletP}w;V_K3)YY5U7Tm;UpL%k^M"
    b"xMMGCo<nvL{+t+ZK;bG30bT68<mA~1>k9y=c`fjrk*ZH<XB57c?p^JB39%3_e9aHx;toDg{7KQE4F@y43W)5115sNyK!5vV2uDZT"
    b"!$reuf;p?dVk=lZ!VCdPz9gi04&wqA<p$MZ@<r&iL7>G;3i}zA?<+!jVA0`i6a-Boh^RYA7ZE8ezYVBy1ySoO)3m9<nl1L1Z$3LC"
    b"Qc~7{RFA-#F;Cm(Q60Pvw;W}%BZSekqBWntS0m>c4_0TcB?x_sA&uDIxQ<32_#A@yjz;KSP$#&MuZ^zlKk3=fiCz2I8|ej<G>-jf"
    b"FP$>6!e6T;|I(cdeSg*Kk*W5CO)6Xhf;oZh+7jYb1^Rg;S@y2&E9h*AZ)p4_H%cm*&#WZ^&V)fAJT~mS{RoySKl#Ys+FULnpYqU!"
    b"u#!05E&MXpiR<lJI6YrmMnjYJ9?v^a$u=Q8>VaU>uyRa^iBWTSbNq~A@HmbTN7QqfGB7n`2Vu!7AAnu>(Y+r8dmM%0uvo(Iv|EB;"
    b"Ly6VYAF&OUqUb~uGSHus?V)v5o<_hR<DyAYR{`<uxyThG0|_(23;IlYqa$Cn*tMkQh?<P0MJ?rlXVHd$>K!&;?HIL1Mh6#6x#dUn"
    b"l+WVXJQCf|*dhVpVLSW@;&m?(wZ`{opX&07%_&=-o3^&j9q!6{eVgHff;$IQABU)Jg7&uu%rpmCqP$jNM>byIX|e{#=h~*-uo34j"
    b"uq05@j1SL{dgqbrM#+-I$E7`<JbS4)+`P;K@|6`SED)w_z(PDMC<%zekNrLK&&ZKqmnrhd(B;ZO5pw2ZZYjm&ba(%F+f#mmk+=Cz"
    b"u(?^cr$N}(31FHWp8lu;eU7ElT%<|Nny_SYPo*mjpn&HE+iL!V{|FK!QAy{~jcz{vQXknJadVVhi*ZSpF((|z6mAScBxxq};I5rC"
    b"o+sCFT!k1}W4CH2VcaYXB@YW^C%uo%143cv$jyzKSzQL>g+mOtIlpK)<CQ^@B%WS@PPPLhUKW}RiviSB`kP|7+Tl`&^!ShLCGWm~"
    b"tx|yG;Kjo{%V_5>6@PXrrwm4o0A|J*&qW=9=t#Kts(dr8so}GuP(@=I9x(jnROl_+3@>bEKdH+Tud&^9WO%zot#r>o&(Q+u069>f"
    b"SZ9m8vfuH#<<-*ue_7h)0P;dp>v%CmOm?msZ)-GBL#W%IkCC26#_D(}c4vjEW`M$l1}Ap)lH2b@>j1LHQ8er8v!bpqBBEL`j4N3O"
    b"KCGT23iXz}_Q`t&u`=mXNcalt$~3Pz69}x=Ek!Xlo>0%c<LQp>t@+DZy7$9AwX^zi%#8<~JgI~+>3^~6Zd5;Qqhs-iw%_n63G7FF"
    b"DiEr5MgJ|tO|sU02@36fF_SGL3UC7KX~t;lyQ4uwZXlCnZ}Z)VQVq>ysYEE}ywImObG%3E_hLU>>rU{huz%_JcSTDq+^nTP5egBv"
    b"NA<+!yT4rgl)PuhgO9XVX>_kfptGjFVos5#{)CtT)P})bCe*$lkS{WsRNd8V49Sm5tM?@?Nhj|J_SKqb-G}60Ix06dVqd?3Y7w~o"
    b"G<_pW>YcPZM2!=o@WqXoO#f+29Ti1Ya(fGlqfb4KW>b=XYq6~En>z|?BZ>~&dX?x;7v*)`Aq903o%`*$*!b@N4`6jKjhCP-2zQLW"
    b"2$d7)VqwE7!94GlMYu8koyVYC4a&b#SL)4ubd^#_hsijYhu;<d(rrJ9NewzDs7IG0mYkv(BInJX1mqrv{F@~*F4X(D9_YeXN#3al"
    b"zPzlRWv&C>?(y3X7O7rpbs68ovk_o=3>P{c6(;oPaGP+D54YNl3FxZFr%xq1I21~!<i!_6_(Y5kd{h@$)J^N0TQQF65|-LnCQVhd"
    b"y*&AsT0jCKXWEh!^G5a-^=y=``>$}Kbufq~+CJP~=%Z$`iC!CutDvv|CW$K3k1cD=rUoX54sdSOsR9glGw}5*n3ZzRSdd%xvy2+J"
    b"I{_}J(GLfKATT}H48W*WT4`%`Nd)F7a4EioA`>i(NuFJ%l7uO$Yy^_y(u!BMg&Qk^oq#2AJgWR8KR`EqS`ayI4W^R@0dU??xBg2k"
    b"N=V?QB8|w*SWhwnQ!E;Ytnn5vksWt=MNTS&DLI}PD%h;)1aWu8lJ<h3;lT*h@~XEgwRooEUm61=5Lp&EumtkfmG*gJ-dL1WvVh}P"
    b"fs(?Wf!_;b;mn`nxe+n0XibPO15-C*9Nm&)exw>j?GuAO%{xVSFS)2vrB!;|L*=LTj4~0*^nryQSS)=u>j$kHv6=7ANB<b5iI?;0"
    b"G80CBv}R=twhvX_+5W+YpFdfiMLoslLzP~hKt@6`n9dX<&iB1J_K$J@{e6|?HxC<L{;}`qx!z#CzVzZ<@@S0cCM3__vs(QCzMI?U"
    b"&V_kk{FkG^5Hh??gjtOiGD&K!b?6HwmAQp1P2fu#t;{q@8@O#W(^=f5CK5L_h<o^qob+}467k2W(vMSk)4whOH<GSfoq?fnNfG3i"
    b"az|RWe8wJ?ulN^}iqScd3MO^Y!8&lby0WNzim}&c%R(aAN`YELK}4?}CL`GTQj|h-cv=0|e=9S^%g=En>ZBY+qfVkvU7DB=J)yTq"
    b"orGXOZR8>=C@^YsTffCiETH8;11M7;s9P8`|I6=%un!!KBG-gR5_nYQ#G2x;NZ6O=B}0!+=<C(jFTT)4PUlb)8LWy}I=Tq7BBB<J"
    b"`iBE3NX5(ZAs_37_9PZtn^sI}Kd^-?s}-d|t5zfTZ@A$54%=ZEa^gtQ>w$Y<RLl$AI!Ivy-#4^W2qb~h_SKzdl*^l*zEwj*mV;l&"
    b"N?EilJ(yb3|KD%onNBk)+k3^J8=gDQPH<UJtD8$qxdmH9We;me8>m?6M`YGFrytuqnyyGAsM>GY3vWIiRF!E@ltXPn8U^oM)ES$o"
    b"m}-S)AYY9DRXNddmbVRv(`R7FED1$y17rgDelyE839VIC2gV)8KLnQ|+3mH7w-OnI3in=jHh6iB1<n`{sFE#l_T3X}E@dDSx3ZO0"
    b"b4!5UK(p`%cF%l3q<<iU4rYLjb*{1Uu8ma`2HbAgg=3243hyItOFVI5=~d>UF=5hJ7-lxUcbo)UZ91Ej0!{2F`!z$g9{6!tz_O}K"
    b"&^OK!=(dcRO)Jad;2_$c9fa>X$P}HB>Z!S7JeF`{jYn{f33f`C`NPF2SteTG7~EK>4>J5EmE#l4+#>^@flmJQqP!v*v4oJ^Q$N!w"
    b"X+yx(Q(YM--|&{n0Rg$|Vmhv!uA99qi54-|FKw%YBu{!Ii!0x9jDksz&lbzar_>6|ksaLw6{NNKlVXjsh)PV4m9=aJZ^w2GZY&Z9"
    b"CnZ|lLX1Rfs_4AO=JLbjxN0XiceV0|GB>G+n~l(3Vnh_I>DjfW0YWJFEcU)stN^1tR4phMHqu<1e-|3S-j-xZx)O14RjlQov6-22"
    b"<k*+dk^n}MgOBG2TtLV75#7QaJ$vajLqq)Znhe6)^PrSeg8FQBdZb>lD*u)Q->1-orAFlp8slx?{2w||Q2@azt;_S90OOuaLMwH<"
    b"TG#Q-+>#p4GK4rGbMSGzS;f0G35BfG-uUrdLkED5e0QHqzk@^vpO1fz@qGDdLOJo|TJ2ifsysO#f2PC=BjonKJ(b{AbYWD2=F1;@"
    b"vzsy8I%(clW`$*X{7L1ope&Q}t$~DUbCUta>Tt#WAGZjpzOjfSu~5tvNY9M>n{87>o<2rv+Z1BiNkWnVm;b#QErz@9kD-Q#!W~o1"
    b"V){+^sYZEpa+)tl-+UaffZR%=i};dYm#8X%*D7}_-S)&;h$1D9s@~iJk%&amGa`!t{*+^{MtvJXw9W;A>7QfV{OLBK>A;Mcu>8&|"
    b"m0Q;s@|Z<YkkJI&>d?cEIYt!w&=~mU!iSeplc^^unltYg!<E^N8-5Q6Td(n>N;>K~SP>0kzu?OK9Spo&&(eC@ouohXv>M-jCeXU&"
    b"tlBUYLWmw{<vg2H19TVY!YF-UY<G%C=!}G&g5F=LcBjz^i$_Pnb1nwnc~$9k)kuKVAK9L!{@CtkPrz1sa&F3_u*^*`2)YYuZ~VZ3"
    b"p71!Gccro9rOF#j$EBo>qb}oqCSsZNZz)V=L?UmM*IwXs6iC+f7kmNj<F~WEewe#&F!wzJ>}b9qwSacUHpT15jBMg4j^)s^)2p4K"
    b"P<bXnyv;l5tXbvBox8Jb#DKlRkVppf;I8B>^koy|VNl@yL)4~YKw3ES(R}(sl(BG%53B^(#XvXMvjr92DMZu+Cw*AVw}VT@u<2Gc"
    b"(Rh2lXFC)?BFFFlilgqJZvfG}>FGGeK=>L>$yYdmdB1^l0jkaEd?s+4mbQ?tOnPz}3zW^@OqUs5c~CmpL_okoS0|;mxv{FT3+MY%"
    b"1j27m=`wWVPeR2xWyYrop)T`^KhnWG7W($K@9e>Zw|OoNO+*Oosabgs+ENly@(QSh$!E%XsKQBW&_#6z0Y{dftsk>5V-U|}B|J%1"
    b"uQt<Wpfnc-rj3pWCvaI5BL5B6)E~&8a!N&d06pr|BL+J|C$o|nAKr=|Fj=jncLg;ew$vYjXGB}J={`tI!DFLC`p9ba0z#oEEC$z;"
    b"+LHA2DV`Ad3i>w2)$`u4bpc0)+Ht(fn37n=$!VdE-(DPOhvulWXol0iXcwbZo}_6dx6kW=ffzm*WY?$*oa2BwuD8~MWtD$vW$!P;"
    b"FstxBlv|aH`*ZQvs*ATD9d<$e1#CjJ!@7QeuHtkT?0<HSmp%;2p3nY4&3op2+PSe1?-R^4I!cD7;ON7b4PDd;A49=AM1$)bp~u4R"
    b"f+fs9Lg#pt+cxj#<e8sjE=*9I(O#VRu?p2t5n7*6R}{b@s_2_u)&5~CNS9@)3AgR#kvvQl-lS3as*|YGLnnMl&YK6J!#%^bG0fMW"
    b">CZYlPJqupE7cwWR*|~l!H!PFO{IN==Hjr{#JPV2kd4c%>(8w5Jzaogkm8xJ=zRK;(%F)_>*sJ=rV0hk{_bJVc^-LszHF?_E&yWd"
    b"&i^NOBcOwIaxtSAu=BTc#qBlNu<sjVCcKj0NxqP9M9u`23<+&B(f2#6d(6#VrlJSg)h-jT*?QJ}elwwS-wK)fs>#6r{;V4e1jM1R"
    b"k!X><S&Zh!X;FUo4mI(SRSLA4537<{0x)6_$SKi^3uXr2fNAhyLdT<ia;?0aDH}#@&QZ<!Lap6~f`<E6dk?l?Vw<YrUvadyZvfnF"
    b"M=EIt(iJ)|+v&|l7878GnLwEFbYV<J0I1c{!!lsM`Bf@~`XTu0y*`WL)W*&}ryz`^7Y=_*{e4HNxIjS&=E1d+%u_Y0VX{Tor_6^a"
    b"Maz|1*LI14mI$)r7PF#gI}&S))n{2;h0wM~RY;t0%UI{e5)g~*ykw%<bc9@47AU9z7844FiUn!Fs|(y{zak_}D-Gm*wESH5hui3s"
    b"?GgCkzl|}YqLzlogK%7ePAs7xS{bLD>AIHjYL=$|fSLjv+lmwiST!O3bOz&!Y@O?dc+)0Y%<K}e#rAy^dREg5v~d2fRWoyEVBfy6"
    b"hB<A8|7^cmtLVA<39e(1ss)6ieOz?NlYs6gow5X?=m=_Z>|`h)FDNYQo9{e>uKtmOfNFK$>`Ac&5%GwRLv+6+)t2}l>Lnu9K?gs9"
    b"EF6+R(lvc-z2>O!*Ip5pbCnsbYJyhr-vT}kT7V)|9=rv&6_9HB9_9i-t~s^u91QcWHfh<yS2wBxm;&$2L!7$zrU$mFUZo86Ar*$`"
    b"Tp7)1%!-EvuO}IKko9G0yct0MuFi@)6;nxs*<y3a?;kN%Y_Z@{s?z{+B(YHZEngTadK@>HegI<B0K!kiMf;B>p8jmygz#ki+f(uR"
    b"u-}9$4ok6Hn}RR`r`LPSZ<?%vLOEvP!!Kx->+d~ol=hELGmeRbNY=V5)?7)RNqN|OS3;}>KMw0`147ts+Jt3TJY>kw<9J1~=@8Oo"
    b"`lSS;wt)o;ZEB=~@N?%ZgR9<twZ7%Ib?!k#@E43X^*c-=NVTB^t1OfC2$BaMypZ-6JaAYtVdPeEo7(t&CR)D|&p13lSH!O-xX)q{"
    b"dCbR9G5r#7=Cw!E$44$#<BJW@I&LeXR(o*;^b$?HK<>>BziL-OPi|hQuTX(R@+w6Rq4as*JmY-#Nibfr0N|&mW({@72H&<$X;TjN"
    b"yYSMw8+D;3(JPB5s>grQ?6%x185PwasZoUMC`K!Z$o~B=Sp7LFYL%s@!_*s7r~XZX9ZRkWX#2<~)rb`Id`RRP*kDEs_B`d%&N?nN"
    b"^gAo+Mh3!#DKV>f-$%3aP^h;{31&Ij9@T3b1M;Gp80MlEVuu+)jZ^3=$7iP-VhOi_t$~6u6BxP@E>)a!AD9sbs^7pH^QPP{dsC<;"
    b"YgRZ>iAK5s><#ivQRakqhq!iK_(mpd`R=rDeaJ$iR_UD?LbVfFD>Ng~#>h%Q3>7a+@5SAkNN+H5L%;&PA(r<U0XaY7%8<l|e-Hs7"
    b"IhNPw)^?Z_p6#I(yb%<nynD5IIjs%hg==(>AIz=Md=`|=x?bOszhiAN!C|E!`xlJ%Q6PJcO<>t0hRrxhe}RkyydaAf0XrT1eR8)l"
    b"bCJ%H)q@$5JG-pO2nvDh8XPce$wV$FSZ*}a=n8H3mIoJ<)+w3FOdYgeo8jm(5I0GLB`2tvb9oC^))n`aI0_RNfxP7N@j>Lg6gEbu"
    b"z~y<i_}PSGA}FH19&m9w&o))MJOv*`1!V-2xwJ{QLg73t&#Q$Q|4xB_d7UH;N-om|N>`+RY;W$jS|#FHxpA1|@@Q;xhv&R*K>aU3"
    b"dQ*jrI;g&cZuuR%zLLG5{8FiAyLw<*TYYZ>vmTAEQU+fkc}T=N_6Ny`bRG!B)0%OT4)7R**AZFFIs!>_uc}Y{tW&V>4>TYXf5479"
    b")my{6pVEw;SyoZZBmo4{O3_m0YQ1!?U~}-COfSPY3H|I6)bIh3eU6Wlqgwn<6jP18O!W5^@F1Izta=wUx4Kc?g83pd$%KN8l7`8C"
    b"l`z}$1NdFcFm!}AG0pBDIJqIM`Z_}sVzWBO4FTy>d@q&AiLY{dDl>$))Lo&Lk9{rB<G}V<{kaj$)^6c|Od%Y)yHI;%J+Z?;5r`*!"
    b"$&9LM5xb||Jv^6gUax6zna)4wlg`w>shw2tKfp89L(t|Jda4zm+C`~_BnV6D6G5op3~UOOJFqMG%Vj~Te1X8$sS=C87cmF}<oF0D"
    b"apBsh?6K_+&$%qt{FfPv24C`y&0yFhUz<^s_PP!g9b;vLk2*X1<1*hDiuFhi!mfU(uW%2Oqa<a**3p{);I|2NvWYwQn~EXN8)+K7"
    b"?-nP>JL-Tu@P((`@$lhLdfin*^anu1;jt*HnzNh%V%#jO_sMTC!kKl$<UfL_S0B}C^J>W1NL8d9c5H8Yq|Y~c@Y&!ag^EB&^xA)+"
    b"6)M%rvbV-OMSx5p0Wlde)F|7N(OMeiY<f0t!&tT$qL=3gt)}HUJ6+xMn?U01|CK!C(o$K69V$cWY{il0l%Q`oEz<?lpcnwY?ofk8"
    b"jrUNba7ag@hP%FbCjGC|>;RaRq~HNoCUXr@CmO5AVPi=wEnq@Q1G%%)xW1c0{iq^AI(`re{xTPL!b6nNquNuS-AVL2IW3Z`NY(@v"
    b"C=Ts2?889Ilcq4!9&^=DUr3&M0w0%Q>IrFi3%h){l+9a5Kg2bK0M}<~C^^qpqZa1})xR(Do=$f&dLC!*4VWH>5$l9K%1lQLL{?Em"
    b"Hm68f-F08excM<s5^k22tuFK=2+&?1&kg`?@k^W?AT!-d?8#YopLNXig^mqh2u$Q(<Njr+RD1}}S(VrvuVIOj)*zPs{Wf~=73zH1"
    b"s1IV4%6z}M<MiFu4|{8Bv^1QcBXniLZ9z4S#_o_%ero{eA}=&f-JOC;Ry64`h6N+UBxY&DJTwtmkHU4x(#RmYr_7rGCGc-)XRNH)"
    b"^X8#LA^oY6kuj8DAzWo@Zb^$+?rONcxHcSFOjYLPfkym{X}qz6SzZIW6{>3FdZy+`UzBRsc+##~J0jH=xeYfo0pzwn%CY(Eo17<K"
    b"+Kui#xTA=tI;aj%4xoeV-RHKUYD`0=U#pUCRvwgLztRgFfosjyLII!TEWm&U!bmXxHK&c#h;(H{TJ)fEO=4K%$LYVUhs{S=#(cHP"
    b"ghDeW0M?}x4Fn^syjq|Xz(YhWN)3kZaQ?JzGJs7HQ=8VeFhrKB6NiD}fD}g<9s*<7MBQ>jDU3yYEv!n)$`pmi*gE|~wf@WqFp!!3"
    b"H4or@@mS0``gZ|L*ogGkK3xvq@Ow~pU1Ld4aWJS=2@xw7iB=0v8EHFF1-i!?1Ry(r(hb2C?eNW9GSYjs3>is<O`{KTnz<IGgm_R2"
    b"k)x=ff%2m?$yM_V4hk$UGM*h{#Ne{J7{cFfpt|r^8}eNfzYfLN0xHP`Ob|`S64k?*QJc=Q;x?NdDT;#ss<9CH@c~3O{LVpVuy_Cw"
    b"<SV~Lg0-+Gru8Gob}-k}ka689Xx6IFKtsPEXuSEumEWQa;5&KqR0Cv63EecJsu5*KPjiAH!DP_M>JL!z^oFsoxN&;bf5k0id}F2d"
    b"rgxaM!qB^LuoAdnM&)D+(H;oA7>$lsY4X#nO)^auGn%)j-g#8<?lHh(RWrM>xG7aETY|I31Gn>ps0x6pUSafaN$9ZEvwkdwC3r$t"
    b"U(uIW_PTJl-?*>qEq@>m-JIm6^+i6#4{dn;uWe9`Z;amG0R09_6mrvWddA{VIZh09pSD~al#<&Bq!;5p3-mBzyilBnwb#bkd7Z7w"
    b"E&vJe*Sd)MX!z^rV%8t!fmuV}D$?IT``vRc(S=w<)J9`lgSoyCxpE$PVBwcKm)kDJJ6Rds6p2~Lpi79yb2c`{9bO3Iqa&6#BRXM-"
    b"-o$!YyjT)mmY$J`E9upjsd_7RS?IuKf%&}larQ{o0Qf~Yp_InsY+sYg_}|I*J0t!Gn6T-sUEENycn+Gr!&oR2XM4}L8()FoW5slD"
    b"-jiT+5t6~kp%G6=kE^{JwymlxeRenQ#;`bOhR}r>^E!4HUzr_Lg$SiPNfifcnSd63XA_d(<_V|nBQVj2&<XD0+sMX(ltDt<<`}gG"
    b"8B60U0N$#?ZBEw$!0gS=8BI;7C1XhfB;V&X5*(NsQ(r%l^x&gPX)gAu#`A3_qG?JyzskNGtVE#@uo}{R9TeJnhW9V*v1Mi}fScCZ"
    b"=Om;YZXA5Y>WdhC>;uveDAgcI%66Mzy3d!L3!3gDJ>|+CKAM<I@JXFtBFPIqKKv$_>mG)1QqXD`^TGO{niH}Krju-ZQPQ4;;xVp6"
    b"n^SY2=Af9XB8SW4C`h%9R=5Wi1PFwK-IbnIzJm+BC07A)+<9kX=TKI7xmy!eavV_8+5sDSM`BL$SAo*TT$}b+FDMrl7q8c9OgjUL"
    b"@tN8eYxjT-o>arO>oju7J+zLvP?TV9r`;W3Xl`Bq#{GTLdA{{>Yp~XFpR=|Dt+4LSv~kP?Lbx)L<yHaYpPlxYRrY-VER@42m9!SP"
    b"*mJo8!2iqY7d^>pSu<{6_cwv!!n1d2!JODHBi_M`eBGMNt$f6!*>P|L2CJA>NvoDH`+{vA@8?3rrI1k{;E-8rK4aL*9Md?fcfcR8"
    b"dDLY{46UDaK8#Cv&Em7l;Oz|cXdp_pQOe!n#ij9MYBy_lSLmOVN!`#hWk&P<BA@!l(N3`e&I)Dll=a#^1ea$>d*%cGj!4|y1)}37"
    b"#BXd%kyNO;Ff%ziSvyF!Dfz!gM}cO!xwU{`6T<NIn-u|n=O&-7xRg5Ya&tg=c;Zj-0FG8-YcPKPVDK>frOrUasiuA9=Jic*m&78>"
    b"tE0wYb%XHXS#kpm2WK3Fmx-RI^d-Q?KBaEdjZ8UG(z9a=eMhg`+zggmI_SQf(z#N$G!JIz9Qb7mhLRR0d`gyMlcK5y%_>NE+F{b9"
    b"OTK9m7J&7;2S?1>t1Ui)=tVn;gH|&&iId-d#{O|XEWEK?RyP)hD-ScsU~=&q?%=O6I#`=SrUU;;^Ko#?v(=j{O#>^Nfb`D>tC?%-"
    b"gZwX(Z2!u=8Hv&P#79^K40`Ig54mZ}Q}T0E(rIHB(`ktJAO#;xAE*d#vCfojPD;G@TS0cLqP}&Au*-;z4d#6eU|mHmDeQ4SzUbNa"
    b"91Uu>D`gPc@#-=5yqA|kF%`IeA+cebr_X@_K>InJTE9=T_}YXn3^1k$Ok%JPpF|aiKpe2!UEPlv4M-6IFt`89V=8mrM0ONMVsZbG"
    b"$`*tw%0|1WDDS$h>cjgdn?N&lG%ITV9lN|mBmI5)1|ElDsOzJ>#yk^pFcG5tLSUU7E5VNTxPEO}P<Y#^01rWfZmtvX9qJWSViRAp"
    b"{@Si*(StypNx(beo0AM}=}7bP9~EFv9$(&8Z3y>m4?x;A+zFl{e0;$|6%p|6!P&)@{oOb5iEV+{z49-w)H~fOQUxU|HoDD==X|+-"
    b"kk6j*HRu$cbmv+l`WhC2&e6+F##;-yMV3ahue@rXw*$W|eivcvTYrCp)CJ<io+n-HR!q&lN;|#Jq~=P$b-W|}bDSXkaq#yxlx)Cp"
    b"48JR*S=f7cZ~5n+-%4X%7sNH>u*dYkZoZRFCAujOH#jA!g&piAT5}Xp)IVIv4!WvC+~QRHw#n-VC^hZ^RE#}<>el}1AbOw+)`6A?"
    b"g3!`uQy{pgn<J*XrC9pdg60o8JuZRz_UW*}XQ9?b19J}78?W~1^u~B)tghx-Azg_Gz|bT>$#l7KQ?3tp1J!|6ztzTY$_&K5w){I?"
    b"FKfcYxIn$Zt`lMT)l(`X%x*yMrf0xk5mbg!cA_F_LKs+>EB`gwgmUxw7Nk0RA9rozMMhNkhFb2aX;H5Nu;Fkva3OW{k63+*U2wTc"
    b"P%m@bY?hkjgX50o36(Ruu8y3V{$LjGK?p6fCwo8&(U;O5++ehqFSTx`>h7}827@xFI|>q1%v3CqV{-uUqL0>&-2u5{jlR3$$hj~k"
    b"d@!;U$)dJKs{tR&i2aHKK1e^4LWBU5H@@bN=#*(g277qIOe`ftlfc3<{2iA4ng%|d=sCkA@TQ0?^=<(6GI6pA*&?rlI=sy!`g(5j"
    b"#rtv~mt{B-oJnj4rb%W?5BpuOE0aRDzV{7gR4XIXxi?0#P+^4d7!VDmNVyv%(0ZTpjDhvd(~gbBA2+nBc8PM<u)OI)?%bFn$mr(t"
    b"|AsK^xRsCFl@^FQ!}iFeg@}9`C!*{J2R&49jZg-sbqfGCs-+eH+-XijD&o9>k%h5ekfe#+;0_8CFAs5~cA0sBO}V6+HxK~jpg4Vb"
    b"%Mj@it0RN2@;(PCd=87w5>L`<$g@{Ts3H>6C}ZY3PYUeW?21J26t(YSn>IZ|udS2^E(w(pn<_-qy}8p`stm_5i~0Ky3VsxJjs>2k"
    b"c5Y9${Xeg33@1OQix20d!6Mf!*xE+q>hF)FU%nWs>#@YF4L=yEC-amsucp-tOIafj-=)?w#&C{3yeA74)hPN#(lZw+B5o*z+esG="
    b"Ryu12^_6}U+n7X)o9g?J?Q!RQ%HsPyb&@^uA7U=J8q_!ZsjzaJrHi*_Q!{z*g=*m!6?@_xM{<fWnhx9n-G43=N}#-6o0wCnV1ou>"
    b"zT1N5Fu8{7-dIz13Cspna;jTldfwV+;x7~jjAIE=QQ^6D>xzD^h<ozA4}gtto?)7OgUw%yHF_h_fP@!Hu=5)f)@3<eW;2XGsQJrZ"
    b"KHCZChg$r|7Jk@%r@tFNkACe5>!do~ISK0C?QKE<Ov~Wqb`Y<kjj$O#63eRWi$0=CCMzz%kO7gqg(=N$1aKh2+UhVCD;tAmNfE_c"
    b"%A*uSQ;5$Wsz33)P_Em!nXrnqjpZ1@P-b*t=k{OdubUXq{7($_&SJxJ@z=(^yq18SXzHJ{v0EVlbM;`E<^z+IIdJ_EqhV-Mxxv0c"
    b"K17^czU+jbo+!^6i22CMwo;Sw6HH5mfo7Zn&n=u-dA|^aSvM79OVk?;5)SLKj=*XRLDEB<R<v~=?^>LKu3Bo4npMYFm&Jj{5)=gn"
    b"EI1m1Z71E{=`-=sj)Nt9DuN*_sZ<AXE>mnOT-YK8mXZvh9I^G*9fxBA(1{!jfKe<O{iF?i@I{x#Ey_amejRq$8t6LpT69$Rv*(@N"
    b"87Z-KD8~7R^Pu-A3+YLU|Lp55RS_C8YvE;~`iI;QbGk_kcS}^_2Y&tMWpH@Yt`$7CBr_+H4X1Z%$IF0~Zz&W0`-wmAIVc_YC@DJq"
    b"0VXz1D4W1Hi|P!HDcpzm5_gw(-GHPYuUd;ih)s!9fOw#&0fqU#h(!|(Nu#cJ|78>}_20WjyxHDEGepZPGFR-o`t|~exEqjDK{Sd+"
    b"I^~ad8u!_L;&jF;t1gDow6(EdQ2LZ#gP1Y?JjA*hnJn6ZHXzYW*HoQx$Ym5*7*b02d~s4q8^3%BDSdL271SN(rN!scr=&%hG|+1i"
    b"Y@`9}Yco=*oJ_)~`}>S~QB4q(`CPJNjRQ0L-^%&@3k_Pdn$#ud!k0jpk_QP;wrG;Y9Q)yrJsF&2z8am9>IU_aX|iy2BpwjT?L!)m"
    b";ko*zajVe$NY_LGG$ih51@$hWcY$`7NySN7h(5Mrld<w(W93V|26I?}tY^&o@k+i4QStotxsb-iI=Lr-8W8c?_GB3@3&X9NI2Tr+"
    b"cu=OjXfJs#__>7r)y<S?g`NkEsQ!2(0wr2`sqDg8qk(5#R0vPQ?cKb)RT%otey&u|IG?`$bz37ZLhJ_ije{r#+*tX?)FD-tdH^G~"
    b"kh+!0S0-HD9)x$Q;OG78V3f}Ks4N4$INe0cqjjhh7SF=dQtTP{@Tr36bJ~%a`ly|3cPZWa?g{`vrXFs$YpZgvP~hN8eO#(MdVfvw"
    b"*5cXT_{^kazUZox02K;N`-s4I-e15s!Pr=qSdX##ZIr5<XbxiX+CVys+w9F5$YacyKA^??GzXNMk8tYOlGYRC#H`F4JdIM{okshz"
    b"uIfG1IdMU-MggqXr&UpB*!rR_Gc}lMR!>&u@~wuWCsOEaBN07VFONXoXj~#OP25%1T6+niUd87l^x2Kx_$z4xfw8atn>80Ga!DsG"
    b"Q>o|sq>%40jj12Inp_leYSb_dX>cI|FY17l@JE%&DQ@b@nHYtN?L;6=?s||1UCS=NE)u^3&N3j5&<j`&Jn!P$HTN_lEu%N>8AwkB"
    b">9Nb`Hk&1K{9T9yl*a1uE;uRHy@gCYimiW7BEzD=LC8LxbJgr8&lgd2x?wKOw0FN#6RS<qq0N|{Ke8|KtjZsD4uqJu^Oq{#yfFd3"
    b"w+{?9@?tKjq$vk6Y@!IS{7E6Z?Zy|xVLTCbO8WAFm#>3E_BwkA{(+j`YFS&OKOB;xm(>o=m^$&Mmiuv%P6wDiKOy*-ZM_{P1E#~5"
    b"9|=rFX<!kf-pmOKC0IW>tft;&!!0yx<T2?uXIIO=0s%H)+ht8}q@M_sX38DEIOq7noV8v--haWXUr(!OqKU3W=Zma;R>kJF4Oa+g"
    b"?=6%%Z>7zG1YNJkVZp)d5!n`R$rze^B8xfFNBXs~+LFsA%WT4Ln-@f5gjBURJ|7FSEuMmU(1mdfrvU5>Q;JaPLO&Cmp{YM~k+rbo"
    b"7GAhP<_^hhJc7IjOG@h1O8w;5K%AD+6>!ZLeI@1HUcX@aCK#F(b@GAj&Ke&hx&5$m4PiIBJ^QoU`rZMk@_UiV0pFwpL-A3m9%knZ"
    b"1k;BAna%zMuud@!u#u(Gkom$!3*~Np*M(7+R4<btv?%MJ2=s*SEVz6ukK8kKnNbnYIz@A|$4FUPXz^~$aC#A~id>V%p*;IR8r@cA"
    b"d{z+}5;@J%^tyy2#|Hi3=>6H@2CD<U5ZleRItQ_CD8xlaI|=NJ!vyMe{-}9GQ^Dh1aN=#$BN*FpVtlsh97-;>lLR)fpN%qx@i6yv"
    b"%lNKone&mHzM5k!njN`U7x+@U(cTyxHMX0DvIhm(Rs}OgowlrIDN>5Zenp!gN0c=1YH>ujMxbq>viP-E0(J;jVyASf+9|chJbuWm"
    b"t093t%-xI4h-j$p`=eD2zvXW1fA&TR8Q7@d5No?eB-zIrskxEKvr{dCA@rLDzrW)G-Tv@JV<#~k&fb_fkybzE(<<C<2F-WSaa_Y}"
    b"Ib$rLo8U#La+0eB^jHEwv5rN22Ed_|s^PrmIu{h8iRe6xO#8--D)lxweAkfqt^VXy<(dXRGp1Z-RgW~qmp|dM?g-K=AwiK#XsO=&"
    b"!80+sfHEtyv(hppKxc2Ui|d@6Zi2r`d~7DWayp;XE2Oo<1!21g^}8iH!-vZ%V-M~#$q`Rp(^v6(@(NsiD3DNc;c+ur4q6CrPnIaj"
    b"2Xdr08Xzz^(2X$wP<3ZmkY0MMpGM1fk307i-D{M#!vsBXQ6n5E4bgJQ4=s4!YuPn{w2^%JG5%6qMOO71VmAr&1KF6;t^>RFvyHs9"
    b"u)fp51u+YLN0PW}96Bn(jf@bkiO;2uzGSln1Ye)fwYHRWK|qvig0ILY1wnM%S7SGF#u%MYUUVN4ZV2L&CFBHJbNuBCuAGka=j6k_"
    b"5?Ejq^L?Z<lLv#gzro}bG$>Ag8;BqwvDxnuTuCdFx)$Ln-A<7?#MH6uaXgl-LnX~;9hCP%_`mXFM1EfU$jYISx?!KcH?n5P_3$SJ"
    b"T$GR1lrjMCR;InumUm=aQW&TKn3Ym6MWI!CYj>ZBB(eOtZ?pCHXCRX{aT@hF6mOr^mRM^55eh5VJpi7Kx_&|@T8)7DZ%NvkJz^w2"
    b"3`=$=7Gyk|s-?MF5Q9Zgi#CA4C$C;OO2La=3Q=w*h^mP_2^o7>=SBdg1jzqe+LPY<1gX3YtVEgGD%v6XGTtB*dg`&UO-p}>1535M"
    b"jq73r+<hwnx(P|l8DE~|6}szN2H0GT8UGz463zaG8i5D2dyF$@#%q*V?rZ_RfPE5Aa#L4|YT9w6*b{%%48aI=nZ*UIin_AAG-F$n"
    b"*0HRy^8$u95X8g6I7g4DAihXc(j{4tN(Rt@PvMkoYojz$x3{rwyhr1P#=?9uPk2vzmB}bWHoa8_133x?5>h*@QPM@K_Vu^#rQt-M"
    b"$LcDeY&gQMcaQHlap8qAXvm&Mb3I!QF^(F)1Rm=cqM-I;mg`JUI$i-+IDK+iKjS3R7Zz%T@J*OPe5OH`lEQp4D~szcg&~2p^Sa6_"
    b"x*p9AB6Bx3^lesY_#Tz4#C($$J>2Qa<znVVlCtg+za>ms;e}k(jzv4x7XTJbG3nQmMIagIiNhNXMzD_b*yojYix?2oT5#DGq@n$h"
    b"bQn0_gl9KMTenf@j&!@8Rq@EQfG_`FE5#NC<3-szJkzX3Lj1%W*oF>DFhry_fGamQ6;Zsvt>(7zt_r2<iO<+&0+=yl)>`79eg&Ah"
    b"Ji<Clcnh{Vf5ZSN^`^I6CWW#(-Tw=1Z=(4&?yO?ANE;Y2c4?-25U^-o$53G8snC|uM9?Ijse^)+65LQr$nHG5oOpFyYMjkG<$YUP"
    b"1nZ5P<o}-nGx>-9fR*I1A5&R!+6PIZsi%nh<!04=U91$B=%5g)gJjU6541Pb*KLijwC?<4rbVeJ$>05$C(B)wrOBc64EkP&K(y{b"
    b"OW4E*h8_?7Srs3Bx2v;C-RsGMLBn|U)jPffmI_VQ0r02H5q`$_$1hTnoWD1Q373%@AH2&+{Jv<Mk1>-f_SZG&BhA^d0+ddjoSDbU"
    b"*kL15PkcxDJynxKMA@lH-9{`_|3sVi#i|#nT5kItuAm37Nq77!ywrc5{QiTcK8P(f$$~_7bgzkG5QC2Cic_@8be$32bP+o=zd3a("
    b"W3YEuprScx4C_BdXl5PAED!tc^bYcX43sOiT3{9DmQ+|DV$>$^uLz1)by%PW<6?O{ZREFtHx@*ZYr$(q)F(?`+G$78?As1m6U)el"
    b"#*{EpC5EVahmE3^+Hw5_xD4;<DQrF}84J7q?DMmrmAw0v&F)b3N@%JWkf>YIjO<!iT=G}cjO}ODkF3Mk`XZ*fhn(tUtz=QVlP_5H"
    b"C}y<@OixHukhnlz(NCKkS42v3(oHS>jMv225foCjcW<YnD{#0f4lxj>!k6{v2$7L_d1BUhfi<TVP{?8>>`>MjT3}rXW?n_LF52N|"
    b"TvI<2%D={28{~wU=qB0PU{4*~c-<=|oqm=%oXRY)^i%M&zhH!R!d=`E7=|^Fr7sx-z`QKA#-TkA1Ft5M{DNOeQ}Igo2H};uCcpuk"
    b"eD@@z|H*68oT5H1MfI}mg|Jm(-X0AaaQ5JslDW}zMT&fAeh!vJ>1)9Zi=zIjY0a$Z^lBDJ^cLPGL<~q_#su)xojffRB*CO%Z~{^H"
    b"jBD5ZdL%9~6d1FekFc{Zx@2$>N(01=opLPpz^t<?KnWvgqK;VrvZ)P1azfDrkDew%*M{cf^;Nd)#se;NNH6o~Mkco=+91xWgeIBQ"
    b"z!0Oo!AP?*(ukLq;RcVWW88A)3dI>n6T>?Ij1LKWrLH7igo2T^-lds6@Tj%x(I22epv&)gR%X33{%utL5<^+v|M}d_LGke)$2?2K"
    b"MfqiQA4wt`A94(rO?mVIma+6=>I+{1=GUq`UuMxM<GX<2UmLl(>0pO|%ta8lP{SmQHf6GIhIZwljB-Vjh}gd0{k`Q+T$?lt?&ORx"
    b"rUj4@iOiUai;=Hy8=xw8pPdu_FyJERrp)A_6u!4iSx^O9b4%l>izaF}FQ-#3n#ko&Y~NDjCPcEK8sMc4XB&`h?vlC=of-=eZN68q"
    b"GE~_mdp1)oY3Lh4kF%kbBD$&H2n^Ch)V(gN%-uAyhCad!PPu}qLaRk9@zNa5slX6AZT+zQ%VJrQCPmIM4ZLVlco)bME};BRix&xX"
    b"nFlXfDkn}U#Q_H>8M?%MKsYoQJ^m!06px88uM^Hzqp#K9yw~yx@m_M$+&+YrimeVF&}SP04WWxhq&KB2IVe;Vh<PUSS$d<)eKz5%"
    b"(>KFi|G@HUwB7|*BFklqMKBhNAG&Vy-z)RcZ`#DVcOGm|Co;_g=1j`8aAc0v;ar)NS|!b}Nf;(ocGFmd`Txc!`~{R54;j3>3C=Bc"
    b"^IW@uuLU$~EQzpNJd1Ay%G@DoPCC^=_s!mC$?i}%&|1hg)h!QX>}6A5zjF8S>8zG3a4f!OlC5_hAUO}vw@T;h7#VYjtYf247eEV<"
    b"r#uMuU`=Ve96J}jf2hh#$MWYIBkmtCJPcR`PC6(!L-AIS@gzd@OSOQyn0)aSy)Rd!F-pd_&*_Ez#k(kF2tFhoa#)g?=mKI))WzBn"
    b"M=gLbs`}2vkGybanIxg$N?R^tB3X|&rn&!U{WQy!K{wPLHLen1yTDm^2K6Q`5cLz^Ib-02vhE=Mvgh^EVEjqGcEAr0#qO`=iRMu|"
    b"=K!}UVGY048mMXoH(i`FL>lDTx6d{_lu0Qr8WJ99&+#fOA*fK0f=EE=fN~_uV5dV^A|k(}pU#XCeYb2N@zO_`(n%Ln%K4tWD;m^!"
    b"FF(CS%8Wg18?0CbdPATwLh)263)Sa9HDBf-*K8J5j4(k}9nC7aQvqmjsE#z~;oSX+FQ%y{$Z`{Ue+>pmR~*>?nkq+AOI|+O9d#nA"
    b"15&FCPrH9iK<7QvHO3|)=ea1F&!rkt?5_C(ns<~N^lYLTo%o<}N9Bkx|AHTc5J8(5E0xrHHc;TD@7%uF%bpAwX#I0n2}DiDytgNb"
    b"oBdsvh0#YR+bCDi{>;GUBnTrJFs-el3J>B05oo%Uf=qbOlkihA#zDwyLo|CmQ?T~in5)=$q18%z6FQChvy993th#d4>du0_Whaw{"
    b"yro4ym!<R^E-@sE(9)LF2;Hfh0i=UKBByUsG+!Da%ZY|w6Vj|sV0%NOv8V1g+Zzyi(cH6lWTN*idYrdp5iGD)+R#P<O%IO@H2E5Y"
    b"Prx1$mq`I=8o;3W-ie)%9^X)MtkNH#dVZ3LXwGJ>Xoq5wjN9lsx6|+rdwdiO-<;u$@w>aV)}><tjOmdk8_^a=tQ6^_s2s<QTz``$"
    b"cMyo)wOPh?Wfc!gjIk2%#UUO0IF}rDm(Wm<IvCaC@9$V8-y0|u9Fmd#Wu8VR5OTL7@%y8yM~jgp)VD+qR4uFGBsv-L;OA$>XfLu$"
    b"@ADq*@GYZL+{<sFls?KSTDG_FZ9~}><Kp#{82WOeai06RHkHm*1kcV)<5&xO4CYJAbT9=c4eo?bvnS1ZCwOw(Bkev#=5k^XpL(vo"
    b"mbF-FaZKe^2uCx=o$9?BY!pHm7g+8xaTG)S=0(9r8Qlw>YE#oQ)<Sv(rF+5riVp{C2rSpi^Dg<KqdSZKR`lOPpu0-D|5PDj0zYPe"
    b"Y%!SdNb*~sFMq-%7zX6YW>Z7R2N`05HUkF`;fo|xRvYDR9of;Y(83}4tv0<tnr5Rx`{T#wvlM8SPw;p1c-|}S{$FyqQN@+t*^ykn"
    b"OUX?_kg8?zfUjnk^MzG98515dYPqw;ZnraJoS%>3p2~Wuu5~~XfbNMun(-q0XPA?=*)xbY@Wi>1J959W#M0~3=dFtdkFGuAq>h>T"
    b"U#~hAI8+{bXe2do)=iOJlTJPj54~iqn2`W3HNZjjQn0#}W>d8JDLWL3UUrkVn!7eX@)6(7c7iixQ*WbK#98wh_rZMeSr10%RD*JY"
    b"RhpgZ*1_#Xn@ko6{GaDxzjOuOi}_Mh$z<`^bIl?aO;}PE19i7*hIa#<gouY+TX!KZ?d?7RDmltDE&fq}yovFKyWR~EDMYV6F>?jM"
    b"SWLfIv(5Aa-v;7&7zAS5ijs~|NVZuF)L|_wx2vm;O@_Osrs`%?Q(H~3&qY|K&OY*YDyUG+Bt}0Mkaxh+f3~=#y?fy$d6Too?5<ST"
    b"F^3m*7G1Gv5BQYVzk|C7&+BbzdI-LrW@!08QkCB73G4<FWM?Z|&U%#NooLMI`~B)Ae*2!;_qAxs2pkZvvQWhB;~&+}R6xdX4(T0#"
    b"TAhicWg?G71zDBhXqC|CN&rmZRFVPT+a2+QYi<;qoddzA8FTq9N@8UXj?U@;oggYKoZ<<WDNwjd_2`?JWOn%`8%us>kXGX#5V!4L"
    b"L_YhLc-Sx!vNPO%0HDS1?&{q;*A5s>*k!7(Y&5hL&`j;nb=`HG#U-71Ete|HvKZ#_u@cCVu<4%cM+Gh17oZeE|5J%4dcD<-A(y6}"
    b"!Y6E1bF*&C0n?x>U~<k_Gz3^sq2j(l4Opt_{ea^L%*;!>+M8D!v)gzBbaK&Rjdkl})$fdX4!3&#@WiBGnhzWFT%(3=v6~Q2#=faT"
    b"6IdTm8xxeiK;MuHvgIUO`S6mt{UsMkxuwLrbxD*~aY+;M?Y>`ADibyGJ^e-mLOY^3%?RM+ZB=;6l#~N+8$2Qmcx-UkRmtroP_7fm"
    b")~JgqeL|6SMjAOLWL@*y_$DSRvHf)HK3ysAKEsYdww&JRh4UkwA+@p&{fL>+7fvRemJiIx7PMYEDbA8w#U2gmWX84$w!yL}yNl2o"
    b"tB@6+w|4p2ISE%GzqQvTNw@JM4Cx)fjWqt-k{YaJRdoza87aaULbvw#9&gQdThlCZK)Y3AGxDC=;LK%sb*ij9^@Lwf9E7Rl-#TWR"
    b"fOtJfS{+s1+L{42C^?MDl~bBXT$t<JE8uF*UMW=zx?Oqb=<Xqzf;8c1(VFB92Y$tYG=GztF$$4X0v>0N5(K#K6LeOX)yG#Fobpef"
    b"BnollnjGXgC{{pvW20Kqgs~(!_e|MOY9UzT#$!p+c1q<VRTT-aNyGo|Nzzv31I}(>4RHNNX~gmv8#o;dT47hBDb=2Ntyy=P`7=3W"
    b"V|_mzgZfR8gnc>!=n^e<`e(hX*jr29kI~-zk4_hM%NSh;z#-edt@;>c2wu4J5z<@pXTp6h_Nw)XF#^S1aea(g?>{otG^<EPuU1F+"
    b"W;Sj^BoF5jP^(;7`Bt`stcE?IiuBjKjZ3~VhA@reMB9H+j_z11xv*Ap6lh&q@{)sRk~YdIWiMYT0d>B_QQxG{kI8o@SV4u{oFuTO"
    b"nb81PR=6Wp=71p{MMP{02E(<r;NDbKW7C>{x9n<@axUisu!;;%^Zgl+_~|3ShW}=g%|@_*gW^=1{@e7udaz{wVR^(!h3ore7Yp<2"
    b"{QGL>xf-4w=?#EUIx>{GL56j@bYRMIX=kNXVo>Z4&VHq}wfTzm3(u8E<j7==2&2y_FcBmwjT8*4VK(4vA4?(YzQPPXLf#lw3axYE"
    b"4zcnNhNOHJcWn-Z&XxqE2IUP@v<RrRYp-R&PvZ21jD<$bccI3a#8-Lm{ATXGi;3C^CyIj=M69Lgu$wMp9&jr@=BMxCVxFZ!anu*U"
    b"=&c_a4MGnKsfXZDM53Yn`eZP~H)_J3j3>SaLR6%2+8T@ipaUW}ZArvV_!|l=o%+yl*f`Q2X-$H;nAjovBXnjp{y02CcarN!pf@g}"
    b"G6qw&JMyB7Tj=g%>-6a`qzL{K8K6+SQc)%Kq{+aA1_XfTs#x?BA4ThD1+jY5j)&x=YzL1s5oHD$ltMzu>sRQp!q}9?*v-@pc+^;Q"
    b"-=9q%j;G>i;rEb?Yh)9?!E+n?U$j~o@0A565M^1ID+nMd7e&mOJ+&Lwx}js+D=(D|VVSy*yB@>c(B>HdwuDs3gRhm*^45u5<oL|_"
    b"xQO)4?rmtI&1e7omA%m+4@0Uv<r!zUU{tpw$K%p^AIjQyRFmk`@|6mf`x~rYg<uK0fR9UC+>wPTrs=eSklIXz`c&Ici~Zul`Iei|"
    b"vayR1j^zWEQquq-F>S2VH;Uqq3-&A6bMO_p@`L+;T{MrbR@tuX&GtgcYbo7w8M$P(VMKgw8cyk+!^HzSnEUmvlv{iF=ENV<O~sEn"
    b"f!FJ6YV@=!t4OQ-)Yi+lHx*x(ATOp`y*}zMAnnhG3W~FeQ9-V-6EQ%xFl$QE!n^pT+JMAe>Gj@Y0bEm0*GzH9Trx0Md+QVH$e<+^"
    b"7Ti1|V9dq#%*TGNzXV!y&a@<nSc>i)uv3tB*=c9YoHku#F5=$F4$oi-_eN(V=Cr7lw2q6)#fIQ**JHqdHn`Y-ZdfAHSZ2F>f8uBe"
    b"+dar<1P2p3bQz~}M#&NpimRl>VZ@`dR7q{&RPpgT3gUVOv4-fIpCor=4~zK<*eZ}CF+d_mKz(b4HZORLNjwsc{KMJkuu*Y=CJs^H"
    b"{O~xGQx1qhb&+x)RfU3r&`N|xc@}Gi$;Kx?PHMfCA^BHS^TQvaOu!J?CE*p3dqzMUq&P2#Ky%2~Q2HlknrP<8+LYm(+(BmZgz8T<"
    b"a4KiCLQE7?=Z78LUt4EstFHKPRWZ)yf}_q&g8+e_BI*)s!T8*u>ua9@KhM5>^38$L4gg~4k3N`PiiHneZ4bp;sU>a$(~%|eFX7e@"
    b"Az75j2nD9Sg^}3Kf9lf}R?v4(<`EcLBALz_>9L1uE6&iReLzAlLsT@gGBJb5YhvdLsz<>VdcR2Rz8hsb1@1XOK{9vFv}{m&Uhwy8"
    b"4wP5Cj4@oO8>$&BsG-FXsb2lZI1wxW)^iruOxZoc`HYKd7`^GZU>~20*5m<*c^>S1jm&ud1y8DPGK7QC?$;G+?|M45T3BbafA8Ld"
    b"46)BPZKI<#lvM`WWpH2=im9yo`2HE{g#4tc1WdzKixP#$FJnwWjNLDkUp9prZQzt22*_|?Cm0&mh~UestdX1kS;Wm%89w%kw5PAm"
    b"SYc6MAOQa8jU{k-Rv<7WdnMxt@}T({d_ZP)Hs#~r!tSv$u7)6);+=;_A!ow)#rlY5=<ry=ZxCyDc;wt?6ff`K+tx{_ftTQqsq>+~"
    b">Bg9<dEI5|B4+GH2g`+Za~V44oE{JXBhl=Jg6HzR>u9yiOYSjNz*b!=_h8_28g3c2M1WRC;&+srOR;;?SZu_c-KR!=g3ac0&P3z^"
    b"e#(9e*fN6&jbY*4!HhCfBr}FJ$qXACok+R{5e3mOG>=KsG@}be-pH1i$1L+i30!DV=e)ppMN#+fQJY)Y23Bj{F3yfL0OGZ^d}8?V"
    b"Y%!U3HA4u=#o01em+4Hx{$GB$kL=l|*Cq4C@@C(@XUDcq5ZAf6iC!femm|gT-=G*%<@iY*)45A?f&m7OYW5hs60Psy(=V6)7s@Lu"
    b"x}Q{gPN_@Bm`Qz^api|HLRJ$1$C}GwI1Zb6`65A?WY3+=_7uwY8%ZW;N<adk&F};%2Fq&%tHzKyhSr^#M8-l5IQiTMcH6lhzZdV?"
    b"N#~bY(#tSb_Ia_w=un?^YB#L!|AV)s9(hRXyf@y`5qz3+rdjqiX19#HV;dWr^Uf>l*e!p?b~_%1tcM~mDGHcEues7;{Fb%_MksKs"
    b"H(jZn=m2mG%p5&yD>{tT)OXH)cqis4srL?(XVv(|m+7nJg9LDH1Bj06$t|a)>3W_<%x$(x{$IP#gYQy=Cs|?h{31tpT;cH9@8BuA"
    b"w7se-`5!D4_)aD#eARO$P+pb)q1Bu|7U&E0#;U<zE)z6>KzEIydBRfBE98jcGOH+F%+VZbJgAcJC)R{bdnFoA41%ScU>>8}o`CIK"
    b"={Rfiu+gX<g=en!5%vkmKerG^tV1oRF5IT=DT(Sy+(;tRAPGrEt2PUm==@YC`eWVZi>`suoHx7m(hqB;W*WE@2kZEqp4_i}Q)*+z"
    b"S13FW!%6_TIHEQIQOYELVgh@e`o#8Z!zY?dhc|QTItPis7;KM#!r^rA09)DE*t@$88wJx4i=*C}g5?7z0i$5y-}5(=Wu9BIo1ss0"
    b"HxJC7U9AIF{h7dVnyfKbJCA~w=v8XlG@}fYuK(7G@DJ^;%MX1z-I0|$Nvc1FR37Kdb|7C~f5i{D=5I)*c}lX?L#{G#{|#{D8BaWV"
    b"a$}vkj35zCJJ{SuYNnPT1SiNo|F2ZB&cBj;uCUU9nV*Y+oXQc~@VW>%GEZ`T=aGokv|*V+%KyLD;+f}SH|>cS3ffYHbTU1o1J7g("
    b"jm?zNhX1kLH4lSFb!AoMU*-XPNR)N!7r<uJ`$&?X{*KF8qB80%++-hL-(f-(;b<cve<&pp-F5Rr6-zu0TP2<I4y=l|J?6WSIhy;$"
    b"i@0nZh=80z!@pON!l@wUS(E;A2nYs)96w7W$^1`I7Oz3RQ3hmwq?PylXmaPtOG_lBzD2q0f8%|jSy(_$Ay1j4)AFQ&<*>Gyl64~W"
    b"D|?9T-SwFY=3#jVP9QmmL6oPi;=%B+8VKd4Gns$O(5YWFh>~zuMG6jR0_rOw7wfad8#cQ&Y?4A-nfo`+#r`K#{K;rP@s&91Y+j3w"
    b"!zh-cojFd3@1^d0fteDxwuZBMhVDI;CzW`6FbTh_@;*(>SN0ZR;a9WX3iE5;P`wakx%iaaQtU7Vx9_ej!o9b45%`67pr+i67Qw7("
    b"u)7e*w6J;GLU0z31=K)AsAd;7N>&z55HSxHA}MAvP0BVWb6VTSu33jF#yoid3g?S~YUvdtnOkkk7r^aHVI+Y}Q9p#Dq#&0gRUSm~"
    b"WrgH7TTE*%w+d1Che#0PjXGYs&>I>M6CyztCv$%`0B<go9~+S-qMKk5-V-dIhXom~@W>_P2}F<9+2=em70?5lylB&`(v>-5<LggG"
    b"S3Go_7I-CUSfk%nDYCFz@0IUK9|>#pCEfi8`9u%5R+Bqz1~7IaI}ou57dd#%s$hM31=DF%zQQ)}xIebkG91~+4NH5_G8!-F8KjHn"
    b"8@$_Q&J0~AADKh$c61E}>H#oXI3oONwAhcl)u?;qJb#rWI}mokQEH{|m^UTUMnf>(U5C}(#m3e_PVv+vJ4Of7Iy<K*+0fgCvvR7h"
    b"(m(_`)8&`y%UwLRJN-{bR6!h#WXd}bX5Q>g+w1-}spl@2mOJ_I2E~B}9K7+51>jg5O)~dIx5m8_HFwNY#Pz3jTU<MeYEJP-dq{4l"
    b"wHK-)9*uk+LiQH9c@*Ac^tiyR8XfBLNR*p7_Dr})LCf7}X5YGEcn21Ze>!?c{KD15(Qq=@t{w5yC$o#eXd(vfB<(n5A8fksy?g3j"
    b"KLIs(l!Vulb|z8Ob)(jLnQ98V9=|7B1NDS2IK;Z?$ztPfm0&YVIU$BqBRjoY6OJ?yf~OmiPjah2*G##BqoS&HKMEOzh9W*2S2S>G"
    b"Q=Y{n8y(dHhHDaEI!tI+Te9o>3~`OuU+GsC#OkDOx^)oYF#*ScCi}!%r^ywwd)CL<EL3cxgj{Bc<_%pL0oR!mEgD(Q2(a!(=<LZ`"
    b"LPX#zbvRx_5ju@u8@Lv!In3^B{Mvl~vXE&JtLOe#^#TukD6e*rRUkM4FoDJMR~wbfQF7Krn7U+p1(3BPNj=}6I0G5%GR#HyBUP_t"
    b"X5sk|BEL)Rtk?cXay}-e;r*JEWH!0fdxD|!ycpJyR`GIJnDE`>T{x{?-r_O7<^VUZMFU7fwrzEE^Y#{;w{q1^sAx9Jt3S1wKS=ot"
    b"qrbt-b~RH20HPda8ik!x5t@j}Z~m}S;*%LDF0_w@RIM)wBgAZFmx_;*kM913;fD#gH}x<#3}ae>Gru=&mg7bP!W!cXsUKviBra4G"
    b"u57XwzalmeW`%9zgZy#MBiT)bmyi0J@olxyPb_b%&M>*VQDIc`iY3u0*UdP7d?eKh1%j4UTFCzg`&xs;`rte*?peL!>wB%_HgFB1"
    b"FM<&<i?tk2UFtqJpWZD}#x9`yd^ar^ugf>jJA<OJ+1)--4BzGRwB@c0(>TE2-~tp~`3x9x!+pn)uQ6gc-HLRKg_#mCLIB7KXyH2z"
    b"ys&|??{C@sMUQ|6R7k0PJ>2-rjTYzcfhJHbkYsd;-Xx<c1m<74jD1=Qu4uIVPk<i2a|9{oQZO{3H$$A|E=j`Pld$^t9@t8##>gDL"
    b"D|Jwn-@)cLr;Zaifiwk-byCV-mf*G{yNec*u}?*Jag9Ovm<a~RIPZ~+_HQC)aJ@cAH#8&uu!Dh{lJdMf0a&5}=ZcEdz>1weFlqT|"
    b"*CaL|0AzC72&p+dtk@HcRgdJ9f07`_(fH2VliZHulmGB7fdPLAEiKP9b?a*H({rJv(cQK@x@+otn(hkxF9rc5Z9QbqR?~0p#rguK"
    b"RRJMzfGDy5LjXto!2{-Y;cth>pMA+RyO#3aKLY#(Ic2CzCbZU~967L$ACqzph>f0qLVl~GpnaBOsYIvyrytjDbW?2W+Z6;^%`ul&"
    b"SCT<69vYR@ITLXLT?JylWva+gV@Y++RVrqE6L}Xj!p_Yj`)UMD7xJtFNkLb&#wH&P=w9(wk}oL$o@xLnt$cErH2)iC-hySS`%?wR"
    b"?RvTm(lLR;uM)5$T;>c4`$1Fs*+9i2wn+|YAf3SUfmVhWuP;GFRq&+Iko<Y(L_{c^0rDkTEXB9Y^c~K`@rI66(bGa_8U;b~!y<C;"
    b"GOPi|DieXmCYfJVAw>vT<<6*BGR7>Y*|MaJG#tdjW{$id>@Ow=dE*3ZWLUAq8SfjN?;P!6<7X)`V5X$640Gz=L(DUKihFQ~vf>u="
    b"{v-`a`soJNz-2;>K1t1mk{OPYj;eAMm7v3thK9ooEwt3maXi$#)G%ZzD>2SaOyewJ^Uw5r@@zRhOY;_;w<U4UEa~)AzaFfa*iVN7"
    b"JhPR^IK|BE#pWmCzZyZE13-bff(iQz1cLTxXd43ir5qRR8BuMaV>K1NmJ;~wXPk}eqGX7rI&Yk{T5Rn08ZX?8L^>+%W5KM^n3Fjx"
    b"dtLWK-~{Z(`UkGeBHGPJUJOvmqdRl>LX&vSODfRBV2(PIn3G$@58ySXdWB*B)gak_G04w1N%bacO06M(r1ZCow2{Tbp=x(v!iBsy"
    b"2C5}T)RLTwJfV?4{C`s_o()oo`UO6K5pX)$xUD+50psrnl%&6oi8n!@Xiieu`Uu4j=Q?lJQCxQ5wRY)dZ&Unikd0bg9%AYRoS6Xj"
    b"9ShskjB1sLq@q#&<1}lQezY3a3_rGOXy{BvDx>!T{VHy3*UL2Wj`v%?{QPN8v9u$YWS^fkqK_N51+Rj_4DWkqhg6v+vK_tOa*ik6"
    b"rkXtzMgw>%2r@8Op<v-tBR?9CEqyoXG%77(t@qs(2>rD)zruZkFQ$Iub#L+sE(E@Fh%k7EQq`s*ZpwH>q7UCkkhQ!vJ$={A+e}m6"
    b"r8~Fd063wT42cK*TmI%@<p&f_Wq`YizP5&&Zbgx&YuVF*xR0jeC+cAxC284h2@c`b5U>vY@ttLi6(rwmNoZSC>5Cey>$v`!&=wWt"
    b"aW@obK1yTq^G!c{E<*M6+(@>{>u@ggCaD}N>VE}bg+%Go?Nz%`<&7-8pDCugB_lc<x91L1qNJ*enOW^sH9Sm-XfoMwx;|HcOHi<B"
    b"rJ^g#dR;b)@<eS#0_$ZgWvs*HRp4@JF1>V_!()b@3dNZ^sOp}0DQAfSMehW>jAI{+CkzRs*URt5LFh0a<K$mQw$s5aBCy$Jx@h2?"
    b"jww1jW5iv*2;Gc0AkMn)>m_#QBc1fOILO`PkpwNGx_dPpRBvuNK&M+cUe#4e?vY`R8a*L=)Ns~75f5tsWxh<Hv)W5B*rV46@zFxa"
    b"US)XaRg|mcx)b*J(fh<b7226R;$I(W79jGjk@6v9`hXp3*My`pLSgUXR-!mi?ZliEn$u8aK~Rxo2hEI8G(j%+w2V3b^#F$==HdPN"
    b"ly&4((OB+P0LWt|(0g>+(A(d}Ia=iZ)tRE0$$YRCuPe}A5|lb($6t;<Ind1iMA#Z#vw#!*iLUZKJtbT{rdu0@fErBFG!W(P43s=T"
    b"Ubm$3Qqz1_5)Y@6s~(cH?#orV`+<#aNHaZM68}#E-U^o=2)_M&2lKlz2lmjDWcoJL^1uoX*Fog&@Yr~-l&y?`q=r=roLw3iiUOJT"
    b";EHk{4eN9y-VHS(#d{Q|@SzIg9CoD`D_{ZB=ai5o2hveks=(l7UcO22MSk#Hm7QS_nLj6WOXG12S=k=a5v0+>cw9}qR#XEb0PKZU"
    b"V^8jJPpT*Ec0~eIvk<i!U}S;>`J&3OK?W+GW}4ji$O4a(fud$qS&TOaY8rwraqx`M<$L7exkN=->>fx0M}ZbVLz|c?@*4+h;~KI~"
    b"uU><Lk=wG;Psxnf!gjq-#R#_OWF#ZDI*NHF6E9ID^l7eF{1U9FLhj_*=CvB6R<1Fxp{WK`?2AfmK-CX~+4=I<gAWo5CD7ZD*BWBa"
    b"Sd|Y!61G+#RIK9jb5@y&`I{3VB3xE-XO)lS4YzBoZRkAUE1*-!)$0i#g1z({Xy{Oc6@A9&=rLQ{N!ICVl>|3gPXhqI+FTc>_~mVD"
    b"Pg)6*BCEK~1g+*aw^J8sIGSnQPPAOeS_<fZ{&`rT0W+{EoZ74OK~)jGOmw!x59O8MrHn81d7(k)Dw&fa5crTEg+*7?nwqQ#V=f8A"
    b"MQ&D$_Fw&T3Km(^Ks`N`bBYMp=;TlZ-5K1qF@6Nj&iOqK3L&tfpLpAj6O%Gp1cS^ES9n|}?-+;A{z^N@B$jry<91rH_#U^WX%su1"
    b"yd(&@G^J=**0!{#0pwaU-2WM50pY)=PHeY1Z%A9}i6_1x@ywve$3Yrlm~5p20y7!Ax0tjdHV2oM*<atQmhgJRQ7KAjaYXr2pa>!z"
    b"4WUTt(mFrqe)_Zc7yABIJEVqUKMLU<?b+YHd-wOGkCdn`dK^hM)>Ti9-gP{XB$xG)xXn54YUZ(20d^#U3lqLH6cu*#jV0ZabMlfE"
    b"OnOdQlgDavKh<E0EcQS<Z_K+=I5KJf+%QYNES{s>thFr7yqQ;o#DFQyGCR>nb;&kuhL2ba<mEc3q&`y@!Ukj;-F}1t^3{@U`b=I{"
    b"t@)B3$Q*HxQo0+>F6#duSWIzWP=T*8EwkG_a7z2)>-TqBP~M$i@B;;VS{DXuL>%!Y&-l48qTTn*^1N1|A-+_fg|I2r4*P}a>sAUt"
    b"XghyAh^B3w3LnD24F+T1a*EjF?7|bIJ?6=xA$J&DBf>2lJfA^?ELNPH;-jIdXk<5F0(-ifct$Xlv}d<yUU4X*fr5J;piLSA9`z59"
    b"4#KG*Li<z@EGh|=C%xmgbh|t5vOgYJ7}o)5*Gn@Sn%X87A!cWU+KLDUp7}`mB9-*SgN-XN53}W4jpI{^5TfZnao2i5BSbs-eYkfl"
    b"I)IhD-k9fv{w1h<q&cbhud=2%pZ%q9y;Xi!ebB=!xwb)t36$8iX<HjkbaXf&B*;h@<3Z*V{xaE9pWM9d)v%Xdm5H&HwhZ*K{2z`1"
    b"7<L%;th5&0nQytZWGBd0Ptf>yMg6SxvA_7reO^I%OR<DyBpV&Q@|I`Y1X}(DQ;bARX6g=0(o*T$3d(o|LR-!{P9Fy@VmK?Jz|tRy"
    b"&}B7gt{k+!m>L&6Jo>`_)QUMUXXfD1ufi^j^~|$Lt9gTzs1#PQm}llgEJsMVjM-a7ZA}oy&eb%oDibjc)WUwh0R-0OXVh9mE#?VQ"
    b"@~&5}3wlQpDU^PZWyhHEDlVp+f4%{h^6{!6iU}?`+-%8xNQOH;Y5TyR_duphD2JYPu;uClj$s0wC>e$}t?ty_T@UQp;p0@l$V5Ky"
    b"+crxAr3HQoj!6IF)XP9o?a-qWh`OYR<@IIYS{gnMi+`H(FXo)OlT2On<W%eHhS#hlqT=3;t~Fw#WRXLt`l?J{TZHq)*9upOMdi$j"
    b"67-pU)T+ebxo=@j%GUHkxPOm{H-(%CiyQx4-~pmb(8|FxkQ6aN7os{Yhz427`N}K<Q8)Kz>-aB{CuQj`g>*ABiJlb(OyCw|8+<H@"
    b"(vs8!?QR?Eb`N!VUz(fidh$QA;ASAICmml!r2}gl{iT3#;?#7z_Vr|f1oRG@e2?WK6acG2Rtktahmh4tDTIb4oo)~WbbUCFdHyy("
    b"Elt+#`kTDdP{SL-Y|vZ=PYQZaD;9sK96==Z(}JVP*IUQixYO0wNZ(O7IQ{yX8OALd0c--$g*xGBG1&XsvLNi&q?y@4Q3#oYOmT2}"
    b"<6kCi6xd`5YB!#t=lrjM2><5(oaOq5!#yPa<X$rp`;RSx5Unj4jq6WaBNaJZO3DE*ZxrDg<4n(6ff1I`3|H$LLnNaI<!sU(lu<BJ"
    b"EYWkOpex2);ikato9%6re})}iATWoT(0L$)+#6_o9`vlF3w7cRQt)l_ajc_7g}`a|6xYKApvX%F>x4%YEHUylfRF*V1O?L=_M&o4"
    b"%*FI&fo?VP;SaXqyM#)#c<tBC49~|xeE;=QX??#IY7wZmf>bQ!Gd`xQ;15krp!U(llKaV@g@UDL>9!p|-XiqK_)AXyE`Mn4YPxXK"
    b"AuepU@;WY-&;y>HG#EwdEbb|f1~`&;V?1iN)||Bwd5T0O@(TQXnIALL<wA<Ka5HQjl}XHKNg#Wd<eJ3EJ%~L^+tVMnIgN55#H-kX"
    b"+BZ&)FB8bq^CPB1S{=uNJSDs8jumsRSLt7vrW&EkSPe-Xu64^Wxhmi<s0IrrF`4nrQ7;w>=j1;Fqqs~;UUn$AN*k6Y?Ql}RY9sBB"
    b"L9pP$<O+C`U0!hP?p&E-deDY;ph}1B>5xL{VU>i8oD7*AP@`-LpEYJ_i%09g6_nPeQIhbRv98{eOJ7?d`0+s2Uw<VWnIMSHT{<*m"
    b"06zmKG3coSF2Owgex?VmZHe=cBg23us;v$I>_{CsS<(kxjy&EBM9g$CGm*E`t6@OMVQtfcV(E|BT!Dg-iP@!omA5_!Dd%r#@ZwF5"
    b"DuX>Cw1^?s+Lk}{m}0EakOldcgCK)Xb-Xapx_p=BL_c&7Wab*v-Ld=eu={ufxS|46$^tcc!{k=S^}nnqRW5i-0!8Y<yNd91v=lwn"
    b"w?GkVpxnmp@zlb%-OPDVeT7pIVl<Bf8(8^F`QKoX%(FUPVa*-mjchPpxSNO}M6hqCezaQ#6T-Qc8;7hU$I`K}yvJwoZL=D+hsqS2"
    b"Zkg-!;~|(TH6oLjjIcW4T~yzee&y3*NR~D+5&^|cQe#)1{GNL2bQ46C3EdBn!Ge2D;b6@So()w6qTxZsv3DIw{IH8^X1CM7V!Po^"
    b"C$Jwz65j5xpvrQSc@k{s?c0geEZs^9@GRA8`5$dDs9m<YySabsV>tn-nb#S`!FBAkNX}!qb0;Tt1zbt3w~_E=7%A;zj{lf^F>4jV"
    b"Mcpm~=f<b!TlN4HK;iOOCMYx9z<i^s8B4;JF@vB%^@at-yYPVD*{@O<2LMw8+J0-Af_4+F@un7);cC?^=c8}k(&~Rf-U3B$ipibE"
    b"OD?g4$S*Rk23uZpvh;o5#Cv%TPERG^TrTtjo=s`H8Kv{c^(8|xb9<bd4ozlaVdHJg4w_UZn($IEQ+QWDyWpn9P%2K7f|fc$i<xZ9"
    b"d>_%R2pd(>9_w#yzfCuuxPo3Hq<FZ8dcHN-<G)_ZM(NIO862gb6Z~wWVbA(WaS^cO!`UrOkZi)jsC&UX3WnpD^E9pwv28QTspn)+"
    b"lpbv(Ufii@{p*^sS0iNtBVaQ6KO1L}&cO`i33uVAx$c-#71E6q`S?+LMnasl@L;ADV%57>C2I&(B|`PRT?3-%OQwr$Cr+MV-8#hR"
    b"d=1yJX50Ci>nHyJ1`|djj4y@>JsGZ|sEQQx<OR`=ta6XS!V|zl6^1@IMYGR%Cy`Cp1w}vFp!1PXRWZDK@Z4zp#wMv@j6ifFHaP>n"
    b"Vjkf^^vp7}5k$8@N3PoBUDSp9?-%~kAX2PnX{;#6N^a#z|HtYzMGRBGHWXPj`AH?KQnNaGTEZ$+-6SgCi}X#p#};^jz}bJhZ5+_j"
    b">7Yzrga6D%@5q^RJ&{dwKbfA|=YX-l8yp2@Z8N6Dwd+USxxL^iJ&DDO+p}8$IanLrUDK23k|TYPI^@0}$kn<8gKoVUQ=Nc7`oQ*i"
    b"T?N*X#=Gp_^TRz{U;Z29gS?OoY-b<Kuz6#=0?pFft!bk{Ee>xphX+8OE4{>mO=}3I1F3o1vg<R<ZpEX;7{kgb<)2IPVYi_fC%cut"
    b"&R&SSx!Yk@y*ix;Y)F%^_WEr{2^`IqF1W)tU<*=2vrF8;N6K}&_L!Iz2ufGW#)n7y;;YMU4jg6EGH42%Ae5>d-hW@)&^J!OoJJU3"
    b"2hn*x@-}Jfd<8`?59bYJt7)fz5*5PrztihwB(xSk{JQt;@?qA&63J&v0L>4fqH!1g;;DpF5awQKqWZy7KIxU)kWq5Qsm;|fZ~pB|"
    b"!Z=&{Yzw<Ft}ufp@d|f#RGRRXM_;(kN2KQ=W#+u3J#|YI6CK^7LwAdwLg$>B)Jl#+Vr{~=WOIOC3x;9Bl{94NC}`-CB^oEelqAPw"
    b"B9rdjIZmzZ8J(Wb#+q^hiU}kMoSRUMsD23^6dRAdwVXCK4*SY)b^0|jk@P*%I1}ZyLjb$j$GMb&R;z;${<GyOMf2~BU(r5s-7(zH"
    b"Xm*Yw#Ly!x+Sz)bf25d-P>c<~JaMd@PL^B1X1#@67DnG}j=QIPrRM+5fzL81P&IkomfJ)=!S{{<37xHi%5H6;K8saLpBihIL2p_y"
    b"%gkRH>XL&X+Y>17#T)c_yPVRPMyXN9FP|+$7>G6OH%BsQ-?(K6*p<^q5%EJ#r3eMj)|=V8UHMT4$A~rGN7q*&=m{!Sn8Kk2nQ@|Z"
    b"md<gz#OK)@i%OR=ak5J@8O`dXPj9$|zhy;Qcezid@uj7UEpQr3atywCwJYj_D`A-00NUMY)Lco>W?xA<SKYJ@ZfvDq8YZpcOkKq)"
    b"g=tIIih2$|8|ANs=-0%;=n7AoZC#~}SEsrt)1J)^?v?kJ=Z2lXU!ej`1Wx@-FK@+q`Jxi287h3)bi_OKz10B3g0uN;{)osmLY>RS"
    b"?SkX*DwZ%df40nlJ%b$jH+H-uEM(1tAewdov8>p#PG)_lh*%*@(F>+U8>v25`Ax${0PXb{^A$h5P3d8QA_|Epv8wJ1qNxSqB9=__"
    b"$;so1M#egXypUPXroZQXIkGj}Mb+>r@V~iE&G4qz3u(g%Mk;;+6e2Ed6B+RXlRHYpDj`F~IsRYB@XH4M1mXbSk=}1ezgYJfo7_5x"
    b"DR6>IZ5eLUM|sAzWV;x`Ljv>RSgQckXzLOsGe+#2wnkKJ4!X@b9a>p50!3Jn0W}}&u6Ha<U?DgsQGrU=O$cUdsrDv{xRoHW;vDW_"
    b"wDb|?E2fWnQ&UpP`Wl-NN{T2N*`9)p`y{0x?P@p`Z=4Ln<Wq=32M2Q6fDHYCGNWR!M`>0Ui7M5p9RGCKzQWGdZi%96_ndHy1*lEE"
    b"MylI0n6|d%DqXH1hB`3+F;XCNwT+OTgbUuj%B1YKQWc|9Ou*3c$Hl{HtMOw!Vcbo7`x|rCMf3}H|1d>ocMIn4Z}sN~oYJs6yF#wU"
    b"(sV)Ue1h(ei?|ox6YAJe)ik7~?j4HVZFJf^aMmn>WyY)#=$)g9vU*QDYsPUx_uDGZJD)Mvv}Nm&Td4$C+2|F@q6K5;q-g*YUj@~Q"
    b"!VVZ%iwaA#`$wHQ6;-8(f^`g;iDLPWT-a+fX%`^j>WA2Wv;nSAwxyb;CU&A8x8EQ)UfNIFjYH^^;V-}~x$O7HZs?eFS@t#6KZ1;C"
    b"xBR>T%@bLjus=?>sL~+sGWAYUr~8V27$=Ie^scIOllXSZM;NZ68yyI5db3f_Ki7B%6iicukm@z;K7|Syh_M)kl-(uiNlO>1Q9r&*"
    b")6ZAWtkX=<F>!dj#a*)DQF0Lo-Ou2duY*#TJyRm@H7le>e8sCaHM8=a*JaM)|Ca0sD4}TXn_IAB!6{bPDM=GhhewfxVASdZ>#JZz"
    b"GCpyWX(E)+p1q$zDsH{&zmP%GSXhFLWQZrN141ZJs)=8P&pSJ1I`v;(!RIL+1--?_N9LMh9&@z517oYyr#*o;e{ANz87D*Gz|D>M"
    b"Ml=&f?Xi71&ByCr7uhDkg`ALm8ODzTOW}tCL&oo<BpS17Oi~JWu0q&-i*W@DzAG#_jS}YMz6e-T0BR+z+gn{k7CHSwwPo^7(v4A@"
    b"za*^NjjZJoisjofmoC(%5acfcul`|mHs^i@v~&KmTW`pGYkf_IGNaWa?CCPwnfM5JZ|0q1xn;#)m^e}rd*hHgXVFq!DUao(usq<~"
    b"F+k^4pCDOY$;LLFmzNk%3n9Sgf!~pwH%O-Fr@pM*^H}0<n7O?^<3dSdZW~~5tE(W-pT}?fdn4+lIH5G!`p4CtY8x;T%?|<yB5AIG"
    b"pP2Adtsp{y9XQ#+_R(t_fa;SHS<UbaLCICWyaFQCV}MTPKUrebPdF$vvk?fFkSw`Cns#ha4{;wjeLK+aHAuh=sI6+_<d(@M&k})r"
    b"yCQ+@n6EI8u7pliCh1?t9USq-e0-U@RN={$N^yCzeb3I4J&g!CZQpr~MkvTQ#wfmgdJzy+%oi@`adOTKN16#vT&e^_lidu~lDb}B"
    b"jX}{krtf<C9;i|+nz1YJA4E7WL-Ard@|nd3#<P(gXe4Q|kr4`v92dQKJdmgs)rINwEV}eE6>}<-4527pu_oT-((GRamEkeN0co>("
    b"H2LcekMfvW26um_sGb5f2Dg*z2LKFby^&ho*wPzPzYCsF7KPi}lpd5Bx0Sf)tqEaS{`@aBuZ52ISFFw$2+StfaE_rog|)<V(U-rY"
    b"#E=yU#5}GLITzW`sd`AGabiPc<ZH}xhYJE}1Ojl(y@y!^ZaoU+j<1O{j&(lX*q=1LG{5OeJ4IOql$c_$H}w5~@AXRpr4kD_{<+YN"
    b"FGnx+u;I*-jaTfDb%S4ooBLbQm(^F5N$-Aeg5K*X-)1)FQJ&-RXze#fF6~#F=-0Hwb7BZa`lBP5Ens$pIBCnufeR2`x572-i?zc|"
    b"AR7Fwn9Kve6H)20Pkh?l;lE|w4i)NACU{@I?o`6BV@$aI+(v9SU2!M2=~VH90SU_YB}He-^q<6CBilw#v+FJem*pfj@FUu)RO&(3"
    b"e1M=c&fJKlq(EzFJX+`z_YJ$;jx7lRwFyA5Gl?pw)YC*`MN2k@pSzb%D{eHvoLPdG^c$y-nM`Tvmb5KANf9d<2k*5_Z81AHtMcJ-"
    b"MX-upMgo=VSc~6D*e{|uX~I4klGqhYbLVhm4`N)ByA!d)$Kg>3fl9K7n@MTp$}0b~1)0*0w=K;k?t}~ITi-#ihwY8a`@7<#L)r&J"
    b"!;?=;IZoJQU7JYQwcg<ZLu<t_>gk%twhaS`k%zm1y^IXH{Vx$!>HCp?VuFv5!cbVS_3`pPN_pwibqB?fwPuNm;eAN_T|3C5h(?#o"
    b"Ppk6XdhQ0Q>&Cd0MqeOf%InUErr0A^E8L3p!m@rO7u){RaZVT`r&=>;f#XkVYjp=rhdA|=TgE>Q=y!Q==fU+r7Oh;+aiy_(ZBknB"
    b"M^<62_vtATD~M@nC!3-&C5}e1(~HY`MFG@|ny?LyvqzGY&MgG6nZ+w9>{lSaKEL}dnjgi(DrW2;hpT0dcI~`8v!?BiJKbIEOr*01"
    b"1x?+_POCI3b+H4{*in3F-y-4sAQEjm-Ad!W9#?XlKGEl0PB{#hA6ovmnitdl!su6iv<@xZXLNB~I!Gcs;447W*{VGUVn`5AiyTUk"
    b"5%(#{72a&(2cMh`=ieyZ_hGR8BogZkbR3?R<0#oeze2CD@Vk&M+X^k<Ryf;unb}2bp3uSw9oNTj4a88p|2U$jA1cT!?r};*Lu{z6"
    b"T|_O!(`f~|SeH8L9`P=RCHkjwzJ;zF8AD(~buZ6h13_TZ58;XVPBnfo7?tsTSw$SgEtmQX6ZvVc%wC-L@#XUVCsECePE=Wzl&v8n"
    b"N5<h)v1#_jXG3P~3^7{Zi3YH+9-i(nH*00Qq!|_)9xXhBJsD!d`&~~=UIEMVncvask7ns-Tof#Go}y&t^<mu6l%J6{<(Ejc*(u=$"
    b"j65%7gnUO45BtHr(9Af@N9dSbVgj`2j|7>f24K`=i$_1KclLoj_P>|uyI$O9hmd2F6Hf0f$a%!e2%O;MHr%6hb+ZnL-mRE4BQ%un"
    b"zyGA3Z@wLFWzN7pgk|8VAd??qelc8Fz@nC<s_He1uRE;sY7uP%s)}sP&yA+39Gp2E(Z6?EFrrEGr*63<R`h}Gk}%S62nQyqp%?ai"
    b"p*r*;b7`dtc21wxOOXmBMEgtlMXi^*84Vg#qmYRS*>+%k*(g~x5UIRyJvmzzX?&OPyV6g13@w=PsME<8y~F&fBM%>Sa`vwc=Az+V"
    b"fPFbtU)h^RAa6ZLwY`51p!;H(eVg#rAhT=Zo-@>cVMj_-pYSn1Ujm_&v2zIBLHC4NwK{(&)wXYm58WyO-T@;qXQ<iJm2Evz1A{$L"
    b"e$!3!9T8m11Uo)T5~hC1QDeBJlJUJ^#z&A-wg~?ztcqkctQHOD)HkjyDs|0*P~2+iZ?Uz!c4R;%a#}XJJcV{N<x@N@M2Jx$b88Y>"
    b"B@9mYGyhr(Z5D{+1O?b#iqTo70T(*;Jeo*Dv>_pgtaD@)-g!i+A|@WWY)5`9WAAmuHjOA9n7O8$_x|kQp5jZL<U5fNv49?TwWpNN"
    b"0uFn0s)GQ(3&3@K2<^1f6XB!^2{zsM!emtLnj}SjLm)3(Z&Qth{8$NjgJ(220ar_PXPk4qz|_l}dA4SfG$S4aBvvtx#sg%yH(@sU"
    b"vcA7z;x>pHOR?wGjXsw06fzT#{jO`IYo)~GIxC;N^$6&OekUp@a+mX!Tz7jj<U}K=l9X6r4-M}Th_bWAg2A<?lvro`(DeRkEw)kP"
    b"N5}*p2Ke5Fb$R%9ni{nY@*jn6JJp0D4G*Y|QE-4q3OjNW?WJ3Pqsvo7C(MfT!9l0$P7kp<21=Q!XWg+xN98QVl?+hod8-V09YS<T"
    b"uglLn02Rw*5Jg=4>hScLEMIKxuFy@aaI*p=&|5V%OAIxLj;!=-J?hr_Y6<pzLP2uv{RE8Tulq;9hN|R5n|9f_T+&UfyWyM>{VQ;i"
    b"ym3w#8LXow!kaQ1kuyd*8=79rEldhxX?HP;xq20pApUT29VcIfe*cna3_^MTy1)I$-33Xl3mqecmdv)`)`9M%y(Is{Vq;wIs$P6g"
    b"<zKMVK;>9#25XNkr;CU+kbtHPb3XJWw?01*_aiAngq3<tM;_K8d8tBpvwk`kSpcn8_i6f{U#9)m>#u?+w|f(|j9L8)#3=aC$PlY+"
    b"(lj_q5h8LWa)Tqz+i*Kjwi9%4u1L2<O_G1dqCx3s;GLdfZXIKsY1mU*v2)3(kXeKX)Et*htXxVA^B43$TfG}u#9|@%XvQa`s;SGE"
    b"BsNg{G*UK((u^+z+}hXXM@_(y37q@JEz&uh)F&}9K$n*TPGcOC3)%!5anfg9-~FupPH^4bY)YHg9!zRRME}{~279(c8D$-^5-|cs"
    b"M_xk{sPjsB&klqin9<Yk3E5Q(Yo6Miskcoh1E=qf;!L9YgfMQH$&RZO{=7q6c>2zdYss6a$UC4x4gY}_EQpN#dFM;*F!-gnpy8a^"
    b"_nUR)bKJ;=#uKf5BGBydcN}b;-m4jFpvcR0>v1{7adJ^shIy_2nVDC2S!*1Iq0Ab*lIpSw3}2*U--C1e8Lq1B%+!#??2hB1=MTCT"
    b";6^)c>>s4E_56Ej$4v^NDEY1PmLZ1bv&dcf;xFHqDw>U3Pmd{j-OEU|^Mjcwxz>sw^Cyjd=JIpFhuK6@PMH!UI=xpb@nRj&OhR?H"
    b"F-@A@;KWMtmDuLZ*fa3k+dX^T=tl8Hr&r?*1_|%xxrSQoQmz0+x5GkN=J;N^0aU!7l+lV2{-UasjQ(!MZaCs+#El=`%VcYF#*pP7"
    b"#kU{iU{NMYxY`PIATJ9fHnd?t|2B)!W~Ecyne)ch{^O(n^~G-L!6Jd9W9x~Ap#9gzf|Vg4t93pHmq$cO=!|wuedQfEH1-r*7}L(e"
    b"UM&rw8My^y5vGP`KU%zC{v+{`<qYeq%9aEn?E|M{TB3ahOkB_;ut&z&$t7UY`v|izLL1v5pOzh$soukketLE?sNfBEBjoZ>ppjeu"
    b"i;S(E8B67f>$J7uNBTcT=1@bA){7JISEsS~<F^YB^cQVO?xz?FrKu0@AuN=&Sn8yOAa9Ng=%50oRZi2f(D1GQWomYcyNbuqkReoB"
    b"{Z<JzSr)Q&O=O#MEaJsl*~tPKV)(=mea#}Uz<YFJ`<@7TPa_fjO>*+I`O?}r*J&x{Y|5OidT*<-SX*4DdsrY#CRpz;nJ8a`n*<1="
    b"KPsnAx``x#w$BxOyH-HvBrI@#ku#xz00DQ#i;3CMnJoZIVB=Ul((vp0)HkR(x8UR03sQLs5I=}!xfMV3u>K%LKN?Z?yBjZd(z8o*"
    b"M#&<lU_3T#BYN?$``*Tljw3el8H}m$lkiZp*pMk{$Ix?&QDq^2+0OTA!bs`&bLAT#3Y-|uJMlfLUvq*X|6`Go*u!5LdSnF4cDyK;"
    b"RR}O?H%p`Y%kN{vE9C|~l(1uw|3*QHfQslbk!hXrfimHGa{_kguxQ1$alNJsyj`KZ#(XInMyvMKClHnX^74O>KA?G)#454VQbw&{"
    b"rN4yZ%)K~YZJq$d$oqqdRB=M3osT_7K{gkGXP$U~JZA8qDF+HebINfj`>N)x-Sr&`>5Z}p17?2Zr@ubz+j46UeQRRMCai#JOv-hf"
    b"H<6}=)$9dpW3mqDE)?2Mj~M!3>ceqQDJ;Y#E=860e(-$db$8|QJ268{*WZuf4=nL&B-^*QEJsdS3ebDyK8yQPkV)MFi;FiZ)g|XM"
    b"388SRcUXSHAi{Qke*eAil;tq5R0$(2zWJ+;!tX9&Ba?IQbb_4T=ta)Kafhjx*qT?js)QnA+yb$PaDT?uAHOR64tX=%Gw~~u_f_Rl"
    b"1G`e>iPiOO6SL9z>mA0NU3@JoPOI6Ra#-K`@IKn#>kY>xAEgYM6UVh*&eHb}!w+2Kl?d6hpK~+^xpgp!U@G1)cJcowvIe-RzU8$2"
    b"1dKG6(ZY<*_wzH!t*CGe#b)i?4LHoQBmM`vqq$L}%$BE>$8EA_@dq6aAd{HUd!^&J_U#LX+qCI>TzW_Z_^Y=N?!>oL;$4G<{dlf!"
    b"3n?8`4}QX*Y~$gcVmz;R;y4M)PFX80!i&Ou#5e!xbJcW~QT`u%xg=I+Af)*+ypP@BJ$N)4C7ehrfF~f!_JY#|KN4x@GRZt?L)DRk"
    b"?D7cj4r|5Gq~9+LGbX+_e<B(IQ%dkhL<-TQ(mCTTT$1otVF=r!w6?D=lyrt`eB9HHhROT9dN#xql}UJ5DmBJnQe;eTkTgFY3VN@G"
    b"h=l+|GQ%XYhn9;{%N__UHZHyXcH;_iN(Le8SGog2N<x`~7fj2rfQ%JapP2&YwN!92e4-(zA~7OrPhDK;GebZsGEYZBx+ohafAwYK"
    b"VprrV+`|1u>0a0!_<%%HiJQ#*?l6D^5-}56FM{!_m$#5CH{m?^Vh!5nDidnICVjMuaM=wh1XMF7f{yzpg|E4mqIX~`3+Zdzdz=u$"
    b"o(^x%FD;~|-RnAZO)A?ga0Olz9^B4Ak9LU1m3jc!9dX5ehNPJZ>r$;~jS|f3@U@BdGnc&L1@R+a@ob&|?xO}bsxG8nUG3hL|2mL}"
    b"PTrAtVQJu%9R`K)W9iy5Zutd=)DA#1mDST*sILBxNIA;3bm(c8^5c_8L-d_WQ1{p7l=Oo@##ej|rv*}N&}5h7DJ5R?R{z)qpsxik"
    b"c?-x^FH?Omi))beQ#>INcZ;n~(<u<Djri_aS#oarloLnaOqL=H3WSca{OsEx(tL`@$B5KKpE~obv>Qj^D>K|IU^m9GzD+-B&`~Vp"
    b"ww{V?R60(Uyo5AzM|%CO$`yT}`w1TV&G~vS!%^ce03b=+6!B6tu!b8f>y#Hga+t0{W*?%}TuEf>)m}s-9X?WE8*m9;G5WWx_e;;M"
    b"7pdpagl{kjq<DN-y$&~|5v`{-xeW$#_%=j%ykDTLNsMT*aKE6p$r?rpOdpB_UZ`=rv<gu>`gXBA!b{oQj8L^&rqC4vC;7M-Dc7A}"
    b"WxDNmOitSFR|BO#dv-l4gz669<6Y`?@|IA5fJ)B($mUJR@K;O~MWLZ4`cy|rJfR=BwGTeXJx)YI8NSXplQlnnv}6(PpsSW^SaI$G"
    b"y$6@M&RyrVAy08C{@5Fiu6Oo>1Rl@`$1NToM5t?_(}?`JAw1^0FJJ*oCXwX_dVEdIzrC8rhH8Wj%FCT60^h-nz5iJPo7#ZTZHwT4"
    b"I>3pGJ%j~+KItBT22Y<XB^?eu{bDw$>_odrym(~wtf&ugf*Pp1^AZ^xk#N><c%kO)oE^_00$K&~4#igr`SlHZqjD#m7QX3i@gb#l"
    b"o+t2sTn;v!Ps{Y8jPt0o3ifs0KRTt$&-HX=BJ!wWBp^(8g#4*a@<3TdfShGP#Qq3S1Yt<>GJ~4s_EF0&zjKocZvFwHKh)!(%sILT"
    b"dr}xr>V9b3jtIvbU@V5#OKX!217!oXzL@BQ2A0{(oNNGoL(eyWtGW^ZjLyX|Un%Ad@ZeXW7Zji)SoQ?Gus^nrdO<1xgddCQ$BF{G"
    b"A|7Wjyvj`zMGG$jnNYV+je1&ghTOWGlVs^b@0vPRWat$Gaq38u7#~f)olf#><?&RwBTGR{;#_eRj><4lJ6|_3ltHdcQ>FX$Q%WZ|"
    b"L-=H{CXb*le1OW@%Kp4kwTqzkC-tOUU{&d)&e+WL6tQ%J06K5$rvuWs`nw^i5cg!$Xq*5aiBxq1oK*pB1f#{|K;kWd8Dt?mK9%ew"
    b")CCBM%*T1B?4I4gm?{LR{Ui`^NXMst==X4Ge)(;`ZDX+n`ZOD!g*celq>D?4QaB*$wUw&gAgZYm?85Zgb~XNg^UZwr;VjwzivXf|"
    b"qvOB&iPvr$*yDw1_qf;ML08TCp0iBEZ{~>$t!@*Go_#pBJiO7udBmSEPANFw1T>=24l;X8CnmwWM`haJUPZ7%A!MgJw#79-gUK0F"
    b"=!xtHO+hEiNUMLEw4F0TW3cz3kFE;F?A#{MRri(;WH2>{Yy^enWc~p_z&Xa66729C+Va@T>?yyM)vP7-4wBe$%(bM_{ygeoToo^>"
    b"7Sp(R4Y(|JY@*}RY8V(EYeth+V7d`Dy6qt5DX{ZoiOTG#c)*_ci9`r}ytO*hmN^@PHGNv9ywyR7nk=B|ujJ$&cl)Z6+)+myGXt;m"
    b"1U=&Sgw2>EMTP#bl|r87Pn9f=j;)J=;Rgp-R!!I$iD#i)vgOif-$yUk5~8F{r_#~=sE5M$5zHXKwFxlv2*JIFvd!X3iHcvV*NWod"
    b"`3P|=u(Skq1aK+){V;z_F8!g;OIzRD0++}Ekz`4Yud<$a0Z_qy(H<KEA?5T;Ow@mI$q*IrH+ftR<}+CFP-~ReG{+yswt??rl(-tp"
    b"^+=Lx^=y3kv){aqgXN~y>2Qz`rMPzrmY7a_*UKi_a|@z&T268AwI_XkeV74jE+C<5n~#mfGEW_524s)wA@0V%`1RpAXSea1s1LjX"
    b"u);nGK(n>rVdrhb0U}6t!FnV;36oKz*>1v%W^yA#M^bh)B_8lYukbuvz?nEHG%uDiEH-hD#+Dy)n5ssi?rzyC%2D5fV*L!-z0CR%"
    b"E!wr=t-K%4aQgZhyI;vSa@x+Y4E%lJ@jumzP2Yk4oUE*e5SfZbzl84z!fSh^g%3t6+gZ%IG#qiFzlQaqW%P2Z{jsweBT*2+><1NE"
    b"t*pqM%eW#uQlYj<MRa}gck}=#coY1WcZ*>|^UB~pi(<^7wbyvzNQiG$$E5D-_q>}z;pRNmSzv9+{PT2@?XolB>ZBWnVF8!+3bdoe"
    b")~=G5vQwN%ZV;ZEHZM##pb7Oxnd#Km$XA(xUbM}MQg!(4PSWd61ft3(vpSRS_25NY(Z0<f)OYniu4D&nb2iGxFkmavAbOGMyB281"
    b"53=J}dC7t_q_odF2gwHZ1~J&#U*K<!6zoJ7anFl9%J+AZE=TyD)E5Xd`^+_+KT@&;)`2q8GamPBpw4uW{%dR?Uz8+MZ?dKB?w1#R"
    b"?w_6BE8AxchF^c)P+;R!xv8|m;R*jg9gtTRl)DOxk}rz0p{rMaou0{&_U-&<jSbLs7|YTi@)|u1vS(0&8wJ2EQXq(3PeWdbTWP}t"
    b"e{He_fhO_$er@p8zmtWgjr#2!1+mar!zAL64*7lGSjWS`n3f2AX|STkt@~IGzLNuFR2$emx2f_TdeaQ)#x)y_R=W>>b0C6rF67GO"
    b"o09-_&5b$^xVcsrRPF;yHGmUPE%;F@U%)7O0``)-SlSFeDcm;gI1S!a_%Q+n?E+t~qxE>5Y0YuB?dnBsQ;fQgf_Jsy!xiLvlp!!@"
    b"o*d;Yb+#J(4SKL~k561fH@mVoI}JWtV@k%~u%?xQk1_w}o@@Sqv4?DBp>c;;)2$Q?Muo$N<b+cTJ@(P#Hz-kTV#IFQ{5wZmMxp-*"
    b"q1R=VL<gn;b~pu4X%OjYk}F&`SyqmQa-w&;j_84u$_w-tNciUg2%&J6-oaF(o%TzrJDF@9oI|K#t^4go%j!TAUNRtsr?@(Ap!(-S"
    b"x5KIdSzidNt^pGYKmn7*e5_uw&%(-fK7p^rXr!Y?Mgrs_u{nu5r)|BW!6ZT!d+7${n!kwxyM|aG$zx3#X5|Mhv|vE&8xHk3ppi)<"
    b"B!c3F+svtH!j2>8cTfnERdP;kk=adlp#fQA+?hztu|(c_u(}Oo`&mcSCEhBw05_))f<)2*fOG@a1h88b@|Xc2Thrn^w)xw-_B2Kt"
    b"xDW-G=BRqv@8oIY+e!Eq>dZ)_rGFmK-#c1~yGuB1HlxOs0Xen@MxMtW`FLiO4yI8=oNMb!*|Z1Qt2B<+pq3(Pk1hGbrP)fNn`e(o"
    b"y`wpg9Q>A#V#qdoSl7tu-#!P?`^NL6vdG~UAg*_%zMuKeskI5>yjGer<y?&PB=IEd?~wx_Cm~1NYH?W@zoW&K%y`h`3V-8@&nS~P"
    b"AC0xuE)TbI@lfVs+=iQb0g5_%Mu}1I7Q?wHaq^EPzHEDAydYYJE%hfy&Xa0+98@?Hg!Fl-X}k>7e+M<LKSopO#cJw9_$E;BQo<1?"
    b"5=ZKar%7-^CJxNy-pe9w#9-E7D36=H|N9P8_oZIGP88Yy3DputuPq*l8p1n^1hJPWAKzg9>FcHO$Mo+X$BslFsuZ0ybUSf%F!{vd"
    b"@O%l=r|fC$4w8Kc)`Sa!3+E^e9mev=-WEuBkV&|f^-hW9jZ5OYPpSK6rk`4VOma<B1dJ0XPy@aJCNXENsPj@wA_}z7+E0K`;WW{D"
    b"@!4D|`v9tmk_K;$TVNr=kyY7ZVHVa!)Xce_L>d6Y9s&d^ez1gzr=i2B8mEgeliiC1fY7_N$wFEfC_i|+7*GdmvHGar4<`?6H(7Y="
    b"$R>u)7VxgA6BJ#hS_!)sHxJ)|UW%mI@2w=PYg$l7aON8dh9a8`-`SZ#$e5$aIUK6g$>6nIW9_NP$Zx5~W_eD}3jP$~%Lm`Z`dYU}"
    b"h!H)C28r&JHiMliI;8lOG2vSs+}r2HuXB-g4vw>wbBm)~SBnIRi9|OgH}5Aqe~aL2BT=Tcr_fSX?EVUcd#*IvKPR_IB+k`=9}a6j"
    b"o0eNjhto6WG-AH;u*azFbnZg=p%y}W+o;B>O^?}+tl`I#Hf(xlzV+)`=My>rOp&(N(-E{kanAl&xFl#2uDNy`b%y7a2jV&@1$Z21"
    b";VwC7)9m{ybL^fG9k6tuE_<LlF-qN7nNl;^(&0Vo^h-2UL|Tf2k=bove-{(V|I<*#l9I792%1^Qnb#l91+@~zfwqOdpgiHB!m>+Y"
    b"D>d$XKX)q$Ror?(>^*lu<8u50*~h(&rx(@?h%I5Ld%2^cY*s~oy=S36F8rUPktI~1A(`QNJwI&K%FW)wp@U~hb3;T$;Y&b#%i7m~"
    b"zlDic5sMfqTB}sy-sj|pC7CcdoNg^izIH-Sg{z~r9TKv?n&!DETc)a<*P0R(-{R$0IH2ZOZSq#F+ZXBnG_=OG<1f^CZTY^vJ`Q<q"
    b"gSMmMM5KDs(WUC6p;Cp5;~A0QWUa0)NABL?&?rCQ7uc<m0~~{Uee)(GRWb%7(bv^%CqEbdbEo!W4<n!*IH^-bf5MTT$c7ABUawth"
    b"<A08mbSHcRt{Gx?)Dlig=rBKJ2;lD^Ox6ztjO$w^qjhPUm>#*oC@Xx0CE;B^n}KZ!_=ir)|2}=XX=dahFu8;R%_*%Q2TXxmkmoUJ"
    b">vU>e?<z`>lfx%%!@}9TI31!&u$>L_KpfH|vN;`|_59+{K_C<SsP~<J5=~3w2!$d2Y?VpYpmV0lhE4k@f`>~E?SP(m6oGshQKgXx"
    b"PeIZo+`dqKzv4<ag=2$R&AlIVEC}(`W$u%Rlt4yqwH<sS;9qW6o?jBI6#cH&+WCJx=j@`8OQpR;4Ve1n?l)7+b(e5k#G7nI>mloZ"
    b"Xh&rIXiYp!s6v)vjHLTnDRo$uXf!(IT@+K%?fR+x&4rdJ;NEswDkIYp#x1~&dcRJ}o?0++MzQUUOGT=O=T7zD6|X}625N9S%MwhI"
    b";Zjh>TExiE!{G>bPB>m8K<;+i=VjfI<h=_^=+5ZD$uJ!q!(ZA!+LF*LVC@dUl`ak9k%|+)KHre9as9h;T%5jT6Gsl}gCGw16^Lo*"
    b"ioGADK%T~}DvPD7Wf_MVZ3gK1!-8c-rq3B5YntMjLhIs{ZeNOH+Snne)s}I}R$yp(kpTaK<>mQ)uY`Yr_LVzVdBV*sv%KT1VMjvu"
    b"x+nIFZ3Ocs(UCnx4Ak}%Uu)_%nTy@G*N7bQm)Y$se;*5VL*T{QRy`&I2LFSVO<qM5m>R5ony(p?x_Zpwq-ZGYT(|(${$FEVic(on"
    b"<u2U!ak}kDqBe9hP*<Vso4528022z=WMRBPq2i@&F_`&Oc{$+BKhsnklM2ESnwaj7okZOpK=i>Wg-4a>NKMDbQ2c-RuILRWtWy9k"
    b"Io~3048r%3b{)>r+EF#AV{faA8^JJVnr}yNw*uYOow?;RYda4YlPCAu9*%5V27ibj<WTQ;=r|W_3qrP&Ax%<SmACe5yGJ93$wOoe"
    b"H1nCj{}Oy`y{3nzL5X8q_yXZkC*>qw(wN$ZM#Hq7tw{=p69)Gg|A})$Ex$7cRa)L>C$f<Hb)s>c40~|nFJ#Bx0i`PMR?T=faQKGk"
    b"lAN+Cb{3V91VHvj<~SR<_QQ&>!Nbn)eouwjLk%A^+F7{cg^=fI%fq8a(=u`q3aT}S*JUA}0LC^_b0HzyXY|$YC&tBHKp3H<uAMD>"
    b"Wu?$r5!pv}vP!)P&$#?qeb%|4y?RIL7~tNKI}~&2f%BA_>H1D?Q-F6r2BK&75cWHelsDXD)lUow3Gn*IsLB%u_PgBBY<U*myYSaK"
    b"w2sg88H~$ONsT9oUZFD*N}>Qp=e`=TU^P?&G0GV(nO?TUSb+OlvUA#3&zdaUyCMLd^m8OY=`SAGuucXOK-V$h`tfeXPOL8*Q#SHe"
    b"e2UB~b9SH+R<>qW>`jU6?gG%6W~$w+;p@FZsmYopEd1gA_9@|jv|g{hE@X?{l<M`2-V4E<Q_svjqy(#3E=J-HKoK_ZnU(@g^~yKB"
    b"o4^o%XN?x2v(g7ZA2OTc2@HZ!CMiZvXL2@{D=edqDU4aSf)(?RDI^A*y6ONDMGNMOyl??k(X>xSz@b2HRehP8&nP_w+8##=u-=hc"
    b"vLYX?XM%~gUeZY<3U5FG6;?qU@a^`wfjW7?NN3i+m(ZBK<7vElxYv8#9rGk?+{qGDO%V1Yy5RJj1HKmMx7!V2PaA{`%(K2$^c}G*"
    b"b_xxzy=t%WhLfY-8ctN6lOom$DrZKE^1;RMKs}Ba@H7)<Ir21aI+Z(|c-4}0ofp-u7h)>D9HtYm6qDsLoDsnTblk+w)x#I6f7x(p"
    b"|1SUS=EN!&5a+WpFKmyr6Zl`b!{F=Gv~mASSkWrVC~oziig9~vs^6AhGhKVN(I;Zk?WzR}x*lEH319xsI}t{Ctfm`FJv8eW@fDS6"
    b"+G0~98}2v_96e+#d!6Tat+I>P<qURli9cHwf1hkt6v8@YU6>ZM*c`8SlL(@AMVyKy&tCwNr<(MhVH4by;WxNRh_)73A|Ye<YC2yv"
    b"O{A?_M;V2!XADTt4E!UaRjR_Aw@QXdRVQqAyV({qZQd%Z<zwb?QsY0Vqg4#d(gHW>L(o|+6W^-wqv`{-x!J)OvS7jSdTQ<?y>i_$"
    b"sgUX5!v?Z)uj>Ma=kdq(8pijRbmXj&)x~gNG7;fqmxX^Lkq@W1W@2lPNAl0r;QT&r@~`9{yMrp)sJQ<Q%^}HvJK(P^%K^ZLY^!QJ"
    b"3Q^K`&EH$p*QB;#CZ81L$zsrYI7QXWU3#TvQXE4>%JL*_g0CLFg)!*QiqI#$-0-+ev%9_-M6{u`3>bo182%c>X?H1VY1U0wXOzU%"
    b"M@cc&Ma^K#6yU#xz1$3UW)@Lv;QoRyzJFD6uc-N!(e@v~_^&Rd<Wr*E^kKz@DN1V8$d8&|0EIcB3Ev6s@yq<{7E+kW<9K=F-11}Z"
    b"%pAM@|D7v6LAuMQ@S+$9SxVRo4`Nf!f^{`oxu=HZi&CU%H1`!z9;Q9r7e738jhvX|kP<9ieH#||+hd`tqe}^AE?Qi<UNmCul60}k"
    b"RLIrvENxLS0IXAuWOGG)#Ya*l!YADbzpn}R{(1t$;<%uOU+Y=%z~Sc6nhi|X2dRX>H3tR<u+^;9u5rs6)}V$$`87-Y_rolWE`;_z"
    b"{G)B;*)xiLU_lRs2u2JsI=81_rKv5cPHUx@QB>8SVtMHDnA(&p$a~%vf>vFlD_5F(70R3jk~&*NpZtJ#r^zkjr}ID0mIha@&X#KP"
    b"NiKTLgkt71Bv(1?p~y4v@t%knUoE}5m&6WiZJs%V)hCM5D!C)?qp2W3Ak$c}nR8qZZR5tcI!Ho(_TXF}*~k3B1~DpsKEhcj1r^%C"
    b"njYoBI>G-^zUtgA3nAjM-fBsuhPKHk%lJCYvU=-YUErMfsg)H)v!p3iJ<W5+2xV!L9MtaW4L(k~EMaje*R}IMMXG>}Sqa}Ne+$BC"
    b"BWrF8(J0@ngw+^}A3QdZ&!<eQ052m{EM#wF<&EMhPzJBbgF#P-XHs6tIK8KSjN~^Dgu%6wW~fqk9*BpqC9Z%Z=heR$6tak+VR4ig"
    b"R>K-eU<sUZTD7?sE6gtfx1StDR$$NzF}wBexBUP@DJwIy;M#~o&R5!(I-7H;OHy?3V{8pG&<)}&NRVlWb#gf$cG=hhG`sL?h43fp"
    b"l-&ZmW3KGUnY*kXWH@GGCT1~kkq6Z!9d=cZ!j8hLeB9`dTJ@l++mH|jgcF?uR5!@)zgSuet%qjSCcMQ*SnBT4a2a~TtNZRscd)7p"
    b"V+BSR=9caeo`e<=L@)n;94@O~5oxQ2W|;d4dZek-*n}Y8@0<8+!$8%j?>MhnS}K9cP#rgRKHMR!X+_n5O!>bos0KJRL-^+6-L>$C"
    b"y5AI`HjObvKPVs|&_`I;T~KUZQ`nv$QQaw1Nh*z!BVejbvZa9Ty+GRV`J(b#=d=srZ(ha9s3!_!9AIWeg_lnl@ci>ZCS=`v?t^5h"
    b"z*awhX44c5`G$%9dAPG(s!g2W^bQYFxA?<VM$@$$NRhr_d$GBEGMg2Wa=6tlOZ#!GW1MjuRsFp#us!r3Bc6Nnn)!*KCdOisSOYS&"
    b"<z~Czkb6zj)CSwIh?8o4Ye`-v;+lh*9-V8AVk*oQljCTiuce;j=Ku>cR0<EY3_{W?l164>qb1$RNUoI&Fe1@;%=&dz6E`5$TkMwa"
    b"Y|q8UWq>`Kuq?k}?se-+c+hrvB+R~5=9Yx>iVN2_Y>@B|u)rF+WmZOHMP3_JGz)=XKok1Ra){99s`j8%LF@4OsQk)ea39Anmn0~E"
    b"KZ<CBj-uQP2-SmaZG4taq%m<?lWum8X9megn<UenFnO&BJs9OdW_;w^w98L}coQUGUiQN;)qffefQJ?QAhvP@XFA7HglCq0E1O>A"
    b"xda`DCwAX827Ab*$T$q^?&+wzbu=$;o~eCl<9O8{+H5S>lBzlFrU7%CXP*3s$xNWtqn#1-{|}Hc(KVW=dIGD2Nl1-M0x8W)fCrak"
    b"xU}0>cnbe2k~789`!3ytuiUx&LZ$d$*+z#4tN4_RoL9VKeMH#_S@DBpUN6e4lPUw^UvsU``&b0-oTO-Kr)1oqA57DNMdywPp{a>d"
    b"*;@7&&m}KTncJQgWjjp^=v0{~^M>*KK8<W7!d2yF7LI2}?{RMO6bWN1S8t0n^7*NaId@y4wORQ8nuces210D^kwR(}U7RiBxTL?m"
    b"$?&+2u^h&#%ggM`Fw-Q|ncjV$IozEq*jp+$3z)(?K&%P=$~EH|HZgNV9lq^XPds!1vDDiX@+L{vgXR@X7=?0@oVk+YJ_p1<(sJsg"
    b"%=KMVeM+V_l`uQqQoHuJ$?Ce!+?viL2qA?WVDz&)cp)f2I#juwkdpMPs<!e>w)*$ixk)ru2iAx#9WaqqJn*dRnDxK;sgyElm{ZUZ"
    b"MJBGf@U@+jsrZaN$D;TDSM%MCNS&KE%TCaupTdCuhq3iq#x(z0NJ~TIW|J@H$MV17c{Few`^Szn@n{9v_F@KWfv_J%ZZ9?29YGxH"
    b"<6TKdW<Nx9(v|9)m&sT)Vil8FL*m&qK>;W^wuSJb$q$pAE9Lrph8ig=O3+Y?ZFD4n)}1T*-lSM|c^ucC{g065ZLJL#JQ^~*^0M_>"
    b"4tJ#=`q`_M9K=p!l7I;zeaWB`k?M|BG&tdWx!f3V+q%>;D!MMdH*qbBZS@>dg_;~LaSL&P18`VfNA()w5Y+WF`%C##kXfBM8}u|g"
    b"^CUTn=5d1rr09jsU_4w<-JFniBas0smK=Qa4Np(JI}}1|yr-DkvNybo^5-{;vIwzNTFv*5*{a}lIsi|Wo;ly@4ZAUBQx(RN$fGNm"
    b"f;<fA<zf2U7o-F|Lb}vNarOYDfYLW{zcUGB@Qf0^R-LDo#6A!d;cp_sW9Y5cW<(?9etZ`VO8!@Vo0V0$7Ey*Gk~OFvV#&aN7e>Wl"
    b"eY5h1G+TKt@Oc<{B)!#Ex-n>9II>H{#!>LLXEIaSQ;VvPSt*whtQci4WbFOe+-EYfGeGO$=)u6<chH@y|64u(B5O7u=TxC6T)T)$"
    b"(wx!&j-;(3squ-462;F6yPi`tZg0$RylAsI!O&&Ns-Ikqp-nZ)#qsGWr0}-)gR$DtBl|F6pVSEc_ZyJlQMeMVa%TCX28~SZ11l)T"
    b"vV;iMlBf~KsFhOdk~^tb$$D#YxeptRyEHLYi&Su+YxmR4c<SI7=U`B<QH(6gJ_k7s0OU`_cZdZEzJA>M2TQvV@XHzl*_=)8uPGuZ"
    b"GyMJ0yMPW!8vGa`AvknCt$aR+836)*U6!RXkb__mo0cJqweak~&Tx1MVf#RUv@6)>g(5G;{v!%@V#`ipQ_E0?z&MW5XmM85Cnq$!"
    b"m5o=(p@dEADW_k`{k*t}i6W%3&g_-DrfBxd#?jxx_I2UCMlCtfutEQ3H88xh*|sa2nQMu4NTFWbBHGZyEC%%u^zq;IM;{msPL=)&"
    b"#s1XwNVK+uo}2`(ke@;c8N3Iikv}A+q{`W3%$wl0woNCU38NU_$J7xXw5}){$?}+ur;YkE)dQtSl&t7)Ku6dbtz*GyOysPI0;sN>"
    b"kZza<3O%><1}{Y&Pd9J=oC+=T-%LJ32}5XHMBv-$yiRT`D~7F1|D!%G=D2{kD{MF%ubW*MnIdHtxnoaX(SI%YhLskKlZWaSmNOE9"
    b"r>W3i$f>=hxJqdL!=!W7crqZ#9!hG{J)JRYWEe{=*iFIqRcGy4P_B}Y=o{scG4bn(Bfi=DRZz6MgZ?NoT)0wyq-=T}5d(D3ww(cI"
    b"h3bmgaEvN_P~Ex=s2U*w1V7ZR#(})D3;G3P2t0?Yt~Ie|!t^IE;j>NMdDAhUYf3rg8w=L+WlB=RS7sf0$^#;@;`aNOR2qdd$v}Ak"
    b"Y0&aYE*&O`idf_r!UX>SrFa#t3z5eFt@2&O=MkNHob*IkO(=`lD6O+-04b%45sA96zVtCz%+M4S{B(&L2$=0;=+5FU<^)f+cgT>E"
    b"(k|&6O#4D&=R5hjbk4L#Yz~lGzh;mYGVDXOywR?LJbHXUV<<fG<W&XO>A-VPqSZyp@<$kmskGcFrA4cIWA~t1@@vMc5erHVt?GHD"
    b"vd~VY#Qj0*RXI4Pe`ng<4PzX8hx}F?r2%xN|APGahlLdlA!v}z^*el`iHXnGHC<u=9a#K<87~BTcRRczhW^&KM#mI8g$op!i_Gsf"
    b"vmOJFUz{P}l5NEH6jgjx#f`fFA_FYE$R0&&6?Oc{)`bc?d+_@c(;zTY*jn8=V)1`_@1^3o(1R6W6PgBn*T;F@RzVkKuB^G(DD%8x"
    b"v-4R7GZ%*?|2<+~CERjjj&ESGW`QbJUC*KQWhSIMD}~No{c5bJAyq)k6+5`Mz4JBU&rs(QO99btCT?d=O1g8~UcnYBO~Nbik%Y>f"
    b"lRCzu;4&Y;jta<3cxo2}%wIuol9{Obu6IR&&D2O%`nu{o*x+J6lR9WSHnH;AqK-}gCq~UZXqMt{=gn=vDVqKH)o_?;X~}Pe`lZxK"
    b"_(s#`(Alj8>~~bSLk2d;asXvN-;qkCvNlD`e-PxC`6j1|_p+=U&O-5rN7_A`2+DK=30(zGq*|oKD&Lwiis3$n+e&@HzR8~bdrGz3"
    b"J(z0PZ^xfY4IB_99|L;qzLJ@J8}=ScUhxxKiO1bw!}0VEa+N_Kz2ub(oXml!K{s#uO5A>@N~div8M)OWcb>~xB}T2GrJpfZg~uu!"
    b"9tEeU^9<7dw<9^5JA}E}9HJu%vZiMHn;%8&MBp}?%!5Lnljd%)VAt$0hhJk7*O*tnnF(MnFucYdKP~I;Rm@fbC-XzP#$Zo28R_g^"
    b"xwl2gKc=0MwGc}4$wjiLx;kd79cranrcV^ufZBn;qxp-k3fWTVzQ*^bX6T``m}jjVjb23BgWyc9a9fXaPnE%>m0aZFMi~9(Ai?WJ"
    b"qho6Fn#~TvExV+E?s=&)i89N8#DI$ybL1UwkiO);Amd`B{|5$KkD{CB*U$l?GXZh#tF<bwBe-4{_90_9_wB|P9UPF+fDXPfYHq*6"
    b"$<DE&%bY5K$i6(dZ2o|g9Rlo9YMNJ%QnS*wdsZn@Nl4}nT*pE^`SP<<f8X8IupZ7^x^Yl}-nRu2|HEI7>5AwvlW5co>del_tt^8e"
    b"(0D=K0wJ6DOL694dvVkm!*<}+@E)u*rE_J>;UWG*??TwAG!BMsy1bBBSEi(7iP5UZW#jHZVcP#svjO8<Z1}~I(gx(*lfNTb{_s)>"
    b"?XKnJ1N>jKxkZK+d!#ZUoygWbmYxBnVf8V)<KjAJ+Ilq7F$W08X=h~nCb8!$hDTq7`-&c|U4xpbTbx#w-*SuoBWU96PiEgtrRl5x"
    b"o#~ZWH8xs@z8Ubc?V-3{(ON*^R^!#20`Co0-C!9|?YQXoF=UEf$Xs>c3{J|R40v<f8V>@Y;%7`>8A+TMN?|{wbc?SM3kRb>>h{U="
    b"L;#I>h1H93Rxwzmr7l7#M}56YlU5&>eJgF~UH6XFK6$Y$F*Wf*m5F@2E3h+{8dHD!XYPs+W0{c-23jHBIiHa8MyMKrGjZrumD%>l"
    b";N7e<+XciNlD=6WOE5SK%Ha(ro#w-<6dhyMZ=oy7-G5*J(lDbnKjW8M0l1tdM=%RxDRRx2l5wAmG&9GBxcN@b<j=^Ov_NP%BhGhm"
    b"qcsuwtZ}qPwl1Er>jI4`L#vEk?zYz`q5RTn08KU-w^n_-$qteqUVGOt#x%f0k4;?s!a`z@;&SsArKet?ta(I2h1=1e%_>?czkDeq"
    b"$us*+=f`w}vG7~<D3_4wB6oH&e$f0afc$<X-2eeuOR4KAJsmWE7rvO$Y0hBBWEcb(BSGs_gI@;$(O=5mu`x_=8QyLv@q<8gZCReA"
    b"_K*%tGgr>GFEhm`oBDL>@3pG_6uJ)YHd}FrZbm<Y#-VSb!5$<l_|Iv7TY&5lxAgEk5)-H1#I`UJf<gS^9nfT~kIcBQI?6aX6Dy{C"
    b"NF(7ootWa3!%`yuC(!C-+)U9tpnbN2)`vr@2_KB^E)zoFK_=y(sEe+DOfH%Zj7bSm`-gaX1D`=6&Bujvs%aLd(@vY#nL6c+i*2*r"
    b")6HA@EHvuMfMR|G=^@XgV2ilx+5r~!TO0hV{p@2~*jVbOj5}j7fhht59RjjaV+}5plP)NX0h^2eFZ{CPkQrcT*=mD|<`_GPjKG8a"
    b"qqg%yVWxPsnAy6YHRi~7JNVlI5rUK@Fz2jSq%rES-|mUACDWM=(Z+!dBiAD@q$Y!VWk3F^Qn1n@-lue$@CdJ3^{}peg9Tdky;m<u"
    b"|5n9+X^zZUXAh|qYt3Pk7!4-px<rf!5N5emXcQ3KZ4WFg2?3u=drNluma|g*7{|V@CUqg1ZK{Cm^8Py&u;b-=CrMM(?b|JGeFUTJ"
    b"X-;iI_sYc5`!vDLm(rcvVD`YZaVHOrEFSwi6LIORt@P6_MJ^C)Fe<%vmV*^KncnM2X1xKit$)*-)d3Lo*tHOZ@o1VUkUmQL3nv=~"
    b"<O>(#1tMFm)xP0?9#2bQNDR)+7Tg)iE~N{)xV@)5ZPnC)PM-F##1X;uF;)wohF<dq5b&uawcR4E;T~>)c}4tF$2X-<$IbhF19sbK"
    b"Mc|w@Re8R_GLPUn=dmJQ1pdQF)igi?la6po(NYwkNx;VnzV6<t;&jGHHGxo-X0;qKHnXKa@V50b4a1evOHXYoi<t4B0Fp1%ryB92"
    b"d96GHY;ulq*4NE-D$SPzXu@l&!Ky(qaekcA#)d2Uquw$Z_>CFDX5teQbGUo9)<)-$4td0sV$!pVf@#iPEd%8gsDk`M*BgH|D&XIE"
    b"LaiPKe&OCJ1q!^<d!GSN`|bxLj!OC5H`nhZuR;uu)#H4-7dz{vjh;A|fa%1l6>A)gxNm$9-?VkgDjH*~%ibsf)={UZa&H`547dqR"
    b"m>bQOWT|cU@07tLm>qg78iDTg>DCZK)RgKKoW_8Cz8zt9T(d-!a~Xxu(kH6Qr|f)Q`Y|rZnlz}J0p#%xs&_kPG0<jnH$cN-w1%qc"
    b"IwHFGE%!S`ukP$lPX~8Gb`*K%9*XCasEx@80beVWvhg(<1ub}cS-;)S2!#sFH1}V1fM<5qmif9<t?#b+^{iZP{wV#-eXtcbmX0EQ"
    b"V=#_((`oY96U23BWNY!rjxFbIBgIxf1EY)}#U{F<lZ%I#L0p{(FmFGT`NP5K0J^rdkhm3UDbDF%*?q0l!so<Qqo>xA4>WLTt&stv"
    b"zZv7$g?@qzw#bT?ww<~g3ldCF*8}8$hI1~K2_lBSjHhE>?mG0Mb4tHvfxcQh*uW+NUsR|>SMIoZFd;;DW|gBZinYoIZB7!QtB06X"
    b"1nNWI^2i`jyXz#^J~Q`et3z#=;@NVASh$%FfuXiNVifEHB#%Dy>rr!NP5hR)s@#Up^b~Tasz7_V4C-JeK-6oL!Kw#wTmZNy>!|Uv"
    b"QrHse2)F?j8<NyNMdt0+4+x&2Fa=nKBgPHDd)1!}Ev$2D*dZZEcj`)TD?nhXe~=>Dh%icJPCwuA1wZOd%yn0ds+?rb(sLSb3rtWp"
    b"B@25NrbRArjhwU?duKV5q2NM5VRlA0`b)1O;;mvM*8hyu6)NIy{LhzRGIoGb&S)DAEw-CkqjDXpqc4F$JOcAi$9v9<me2?PtUmr&"
    b"+!KXasf2;iMp16d1;L?pb3T?T@_f{DeLBgk9@LhgY}q+W?@X%4qo9SAozWBO7^R2YG!c`GV_2}vtp1b2|13aADeT&#OJTjtWm_!U"
    b"wvZbxl6%Wn5Bbe1iS=xilw_?JMa$kW0eOnEZdWfxG$hyc(qs+IIwd|bMCD;Z-2QF5EDWVWs=#Bgf5$3(WjD78ad3#_9*P$+5^4bD"
    b"U2v9~?mL3}o)a~6E#=|b6-*R3#>-PePgcq^F<T4Ujsr*>vynlTIX&h%mhYJ{DBY$*2%{wNU~0~(k~SVLE~{5~*>u~bVuC-2jcB%r"
    b")5~#v#apl0&r+UBmX^youyrod(vCR|`O@nH@)TFfJ{_*QYv6_{*03#HJzWt~F{l4F56@}z2)vKqio&PglAStKX3>YWlkX~b8w)hj"
    b"-%1*P$^G^)fAe<Lbz9n#HIWR%95`r%XpTB&PTDMps(h!v&$^675F@dF6*tboZPqQnEbXfR`6;k1>*=Ht(B}12g$;*bOMUBB<lJeo"
    b"NaN=LN>b3ZBc@d?8B4m&)Wu|nHDxl(*Q9VCl&+uX9s_qTw>sK~Anx+ku&?E}e!w)Z3{<67RMtQnc;0R+T4}(XwbUH~?+F)VtvRiP"
    b"*#VB*2)I6>jGp0stw9a;bCVH^BKvv+LU1`Lt?0>$SEVSzwF5}61b?tPOIlofs*z!kR|(=##@8uTYGv^chT%!;xf7i|B|HWfuYdo?"
    b"aJkVF{8O$cYacdM;W3xQ1|~r6BnKM$eOBizKiFcA6okAEZQCef2!r{h_=@nvDJ>Pl`)v%Yb|9uKc}9{c2Y82i{qF2<530dpzm#BM"
    b"!}+y^bfic7Q?-NVd*NY8tP>J(($q^KJxh-c$K^ZN2&M--D)h)DR%(hx-e7wIYDjPLDdse8K9h!O*)TIiIe!7ap{B8*As)*}H+fc)"
    b"{u(p~4|>Ndc$yW2gSp8goBeV6lWMFJaJxExzlEkwjJ?f@wjnWqMe%t=oBjYj8nfXTQ-CFeTxO{)m=Zs^vDsA(l59$C`EyMb(U<K4"
    b"(l~=#>_z__GFkTQHQf+QtXCyRPfakd8*N)|PDA_<rLt1HYV?(VQN@?MPQmW%lLn~d%aK|<j0(oG?~DPzxvQBbZ|?tB!(010VhGXO"
    b"zYfAqZ`ZlZgd^;GCeCg&ONmdkEAm5@c7%xG#LFXdpbFqQH%om{$3-ZVJ)SVeO#<iKoV>oeeHMl&s*iA|*m>OZr%u!fndbL(4|h{x"
    b";SHrqge=Ko$bi$yGlSXEHlGpD*6^++r3d}z1Vgn%(~t;t7KE+;Ym@jlV&Pn+N#p`w%zcki+m}u@ET$$;@V-Tugfxgij1i44_etSr"
    b"tC`LR5vyGtAf1fKEb_v}mk;x5=8FHCrhh?vritAp>&SVs{Jmd3hMs43=-F(J^Y`_rQE!5sWY;PLiSxDi!}MMExv~0&n0pq6O&pgq"
    b"jTNxd;k?kvaVqIba^1855~K?P6_hR=VTVJQj<QlVopyF=!(dcRAHPT<Msbkg%T-6%)3Pn=`!@1u7GqwW96Zj{41>A25*ab{Jt}cL"
    b"wjFR*>$nj&%#UI_L4R<jVAB<WS;4M_C*T^qQtU>cK<gn>$6*w{f-QiN9b@hR2Qpbt1}^_v!Y#`};!D9qVm`P_<8TqZR|K8*BC!4o"
    b"aM^Ee45AnUGs@c3^g68#QPbw%T2EQCQ7Kplp2M$;UD8C8BV+54>5Uoi@E~&SCPzvl?Nj!Odhs-U@nO+OdnR8Yf98<tvV#2~)qU?x"
    b"JabORZo1yE`Yfdl)B+})TQGfV0lkBZgaS^nUPu$O;DR;Ka|Er<lgGmLW$SQ#6(Aq6B`l>1QX#dlp)Afgm=gN}aOMg@1?vbEi!-*|"
    b"3kl!!m&&E!3-nIck`hM>Po+L*!BL1|ruW~>t|BDz`-{kE+YZ5S&(^Vz89;jmfie|P!pRY6y)spd*=a?-^S)f@fDAMZcEV+D0Sx*1"
    b"Ensk@x<HeH_aLhP>NckNo&vm0WBK`&6<3pX-6*w*UIJHLl+T6t3s|0hgwnezT;|Ojtl6^eoduAOOgFy{1qQVY`ffdSjS~Z}uF^p="
    b";);|KceCe|U^K<3Mj}<)^OJFgECrf@+Dt#%_oM?(X#n*=GW#RhtZagJjHP$52YUeWFE1YhvQL~8o!FhpHn0OmqbRu?7WAB<uG)Q1"
    b"aJc5aZV{c=UUI!AW#U~hPYf!So}I$q4-78fRZcU)lwx?!3k-AN==9cmaJ4%tQ2s(U7u`=gchh9&{f}Twl`Ds3x1hfxA{%s<Q&w0r"
    b"kO<h-?5Xee9SR(7qe0c1)-e1BYm(-wc);BaqJ$UbUfqAfI?5#)m%Sp6IKG%=BLhTMm6p&(u!!~CTx&y;tT@&t)BlPx`qBn_A2&V;"
    b"m2r1*9OxfuxnKWL7#G>%vrb6$+1)Xcz4LH2YqYeIWL;VF2-VtU*BV|5>KBEKKPz}<zMkJxd}L;!MLn_G=KehTvF`vl?!?F&LFq^X"
    b"FPB%q%q=?nD!iY*1)YNc8;orKz&62lofe_5?hbvoRS{Z!XQ^%9l7_D8;yRaghW3|`Zbb>yDCp+nDr<eI0CL;xyy_cGS1Xf&hryW`"
    b"RkzP=jM}Ou#lmtP+`d{#Z|0;R!2jatr}n3$FT=ev*JZkhc<eFJUvc-VYs12j*FEk`tf#!w9U~YXX<U*7tP2yy75D7b#2ADkn&EUI"
    b"!`;E`BEo%unbxHDUdF&oE8R0X7^-p3Z56z+XoxL9&uTc7Q2L;6ypqMm@2Bj0l#8e_KoU(@mS&s#T!m*ke8^{K5bWhRSP>*%fXlwY"
    b"JxV}~tWd~F8}K!igM9u+3DGRRGf24-BISEGp;}IP*_33x!)`G9?AY;uW~43m3-E4dCN2vkc7AH<9XEr#tZkXh%zmDkG6#=yHD>Z+"
    b"c;b^YLG39aIOnw5SVgRtMDSx3a=RLTjOn3WNdi|MdJ2MB>3PUK0q5nRY4zpYV#+}uK{HL?N|x#cidgSdxgacpWK)rO2AL`^r|rTX"
    b"MG_;7Uo48U-Ln@neqWo4VH;>fF8!|&3qw{sfKw_SYdc5FLn3`P4C!i{aY>E8A8M8Pjmz;Tq_R&(?c`P}@HIN$^T?f;LG?>g^Dx}c"
    b"h7WQ1x0g4b??@Y8?eSMk0CnaMi8cg@D*!n(KH;7KY+7VSRY4g~{hyF%ym9i`0yy)08o$&Z2r3Z`Pb?%o-^=ocWNwoKmN|V`O;+$Z"
    b"EKK)b*i{JhBM=CA&CubdH*e}cj0>y_NH&x06cjy?46_}SlEw7pJ8xzc%$?V&u>$Ihq8-3c_@6Vuzw{$LTR+60>SX;S7DNM0=hiQn"
    b"uwF>(TrDeg)}C6ei;UI<OaKui3M9yoARKDyfIRBMXKVzT%o9#-%M(($sr<5kWN6_Uj4)o*ap}m%=z*C=Xm|&?utWga6e{q&>wPLV"
    b"4(ie(Mn62G?{n`jMLlxvkH(v2J7@+PeWGLfJh@;Z^9vmVtDGX8v}!bzN5T;(fmtsg%z~vp^Ai*R_%}Spk90D#!iXdL>=4VpZSJ%C"
    b"bsWK#x4<!PWkyXb_=V$j1s+&FsJu4CDdpZ6S$(1#*xhq6v!;nRL?i6V452uH6)S$_;=kyB;+NaEcZ%vK_>}K-3*Md=CyBM~A|s~R"
    b"yfZ6fDedFw_xF#=q2mNCOE1EigQBx3J6Qap;V<n0+fgHxGgHcpQj(&5IVY4r>l(Xg8cug^=&Ol)$bP<%XPtWTW32<2ojG}QI<8TB"
    b"Jd6qA)G5xj_@R=xT~=f+I_mVK#Z{ZxDqlLXM4V0I7k~JuXefFY*%bHOMI1)|_qgUl?CT?hPpkDY)0iNgoG&L9a{LG$AUZ%tcWTYS"
    b"1OM%*{@?K_8pQ5DZO}m<e-&kw5*fv7{^%`{z=J-7trKy*kf1v<6F=3-JRkoKmYhy3I^L5%>SslQZf2a-{B}|A^hX<Ws##(fFN0Bp"
    b"e3vo{6|ZXO+Cvy!lJ;6`BZdnWR8{5~o^BMyQ!qBz3}*1gDJCKzX365v1gX)vuTKgD8cSVwXiZh)M4F<gV+XW5PFpGh_*s111(&u="
    b"H-@_FHW5$VSxl5J2%O(`Ut^GPlMvh}`%81uScY`NGFS7YJi;~ojIu!g(4?3^z0%PVN6_pwZxy;S^3NT+``3$!saCsIQ;GR7{cO}J"
    b"s$pNYWA%05LmY-IgQsTBbM25-rb}U#LDf+GwH{=wYy(VP;1QpOcfF@yb<Dq{rtgB&F^1GcOnpNkVv94x2gZ?3c>6!Nfv5t5$g)X@"
    b"r;l7=Yrv>i0;ar8Ng-8Z3iX2_`dH1#TT35GV|=l@^l88CZDH?k!}njpf8S1^w0W6~voT_dNZQKhaSnj_R<a&0#&qEW>IFx2FEzef"
    b"?I&g5WxqM9*uPdHpLSEqAAdr4G~l-ciZuv@<cV8|oNz`?5T{=*@k6IXX4yKT<EemB@C6Co-0634^TwAWLd0<%yoiULvIal!mvjES"
    b"30ra2lz&x#(^mL{Df;C&yTsoVg(*wwFGMMHyb_){!XQ4|;?KgG8N90-=DojHNri~6hOxF;fu1yHEHHk8;T-B;aW9SKuoMKQn6PXK"
    b"SbzAUzyF~q=dMV<swqIf<Mfz_9P?3#PhbdB<8mG7mzrBGP3faQDsnU^V(s6B&yeVNbdpABd?ixnv^eu$N{N%-BjZ?Et+goi?j!bR"
    b"VLs7Q-&%Z52V6$EkWw34ILdXNqfQKjmce$Ah<w<5+%LM0+JNO3Js>A1cuhdrW0Uh*OA0u+%e#(O9F?hzPK<m}zr0Ar1-Z9-P2nAh"
    b"kJ+yUn3?sB9anAyognHrI=SWl;f-(y@^arvOnN#*0a1WA;I@tiTH$CeOuT9(CnHhU&m5o0&uu9l%P{A{4=5O6(dguAzKI~N&e>CY"
    b"m=EqNiJyVy1cjQDg2|Klg8}49WZ@{aS7-nORHaU%`WTC4&*U$8vcp*8sP5@vnrKJlw57pp1!kD1Pad|Ba)|52;#{$pS~d!`SGuSg"
    b"Xwx2YaHhUmGCq2%<E_u7TI97t5}&EFW+}T9F)vrS&pY^)aJ$0nChc;9i{-?h;0X-q<9`k1ix}r(6bsSmadOGgO8r~RqdPMz5FVil"
    b"xh@@RXQ0fFzHrZ}k&OpeOH2Y|n>dh$aJ&t%=>sOwUcvCh$sl+EFh_D+KG?tfi?zsNAoF;hGj+SaU_0^nuw`$zJb*nBF?x?tT8EHN"
    b"mad#pPQ13@vE`%rpVA0PV(W~-y9H$~G<-i!kDQhVAw9?jjm268!Wpl=%e1i%^bds{ugnvwc7-@M&q6YbTVuk#L^SVry%kBcqRhm$"
    b"{Ud~<cJ$qh$j0xXd^~CN%AE_S2fVLhUvrvtDnRGOib9XS0;;y9fq=u3E;%ge<h1xKX4cR8yzZye<j=uzrByE+Cvh}}qV3dZ;T6-E"
    b"a#gKgG`?x<_Oo@Od|ptLYU>P0R}o^l7Y9AjKX%`T#cUHP!>SjT$U!y(0N5mKY}uQuvD?dWR{hf!(`n6)y33xM#jg7hlD6!J_7%+M"
    b"xRv0S^<&b3W5yN=W^ACP_Mnr-<*ZangpK$6TDlc{hm5LE$-yvE!%k3{XW-r{QU<Y1FBhQ*jI`{Y3mU0HR?8jst7~4k9jCG^J@7A@"
    b"a$0bMQS{)u@uA8$+2L?A#WOMma81~}67DI=^Xu@h`Z3do?pPwt<HVD{s2fp)qfb<>r`xH{cmZW)1FuHtkf}`0wwURYsuw$gbCkNC"
    b"y91<#44($x;tcf|#7s9Jm(YD(vvF5NmR<|vj(f03b8Z*FWXZms4o*p1NN+~?cO;_(q)ri4CaSY^$wht$Q06OlF+aDkCk6dY&}X6l"
    b";|wHF5q_7g5e~{K7VH(AEM<$V^7unspn=rtshYxxmzeb^^!U?#@by6ouAU}Ji$cK!){OI!48QNXOcoX))OOu~A^I0pn1Fx_B)$NW"
    b"yg<apcgfx=G$IWC@Y|R6I=F24(RPmw!bXEqB6L1^IDr7@XDd4c23Qg<(ct<1qi=;i%y<GE3jnGYC@*gCq@i5B#=Ad<WI`P%cwbmN"
    b"{--3x!o&|Igc;3S*=3C3ECqAoV_rxrbGFiufw3mOa+)(5<bJtv7bj3KnU_B!u>H3#Ea{sKdHyU2ugVk3mJW)Iwh006n}|H4dh0&8"
    b"|0a^m;`}i(CUx<ydUY79aZBXZm@4VUteK5;4eKO26gcJwQo@VPiYl*~LLk-U6Em2XmCPxqRIbaXF#)ERv)!IL%6^2P=W%tEh4E0g"
    b"5-lJ$Y_f8`$9{e>3trY~$EHInLXWUt?l!A1ysC|I4KN<TVQ|ilT);KvEQ^gcgBwpO<pAWqfiKI1K$F4lg^*=V6mH;1W%F{vx9l3{"
    b"GNlBUGB1~|<kx&~d=-V(ev=A6Z0W4<)b$A3?yc(3p8Pl8BxZRDJMn@lokuHz>Cq9RyYJwzfjQ@X==hcu7OZAM(m)Sy0*fJYX7md0"
    b"t0;0)1&1)#+gG~}bSIgV*#%uH)%*>FBM$8b^2tNg-{eT-NnQ<FIxF!hh}>oqSrn2WZM-AT1_oSb&$+Ly2L@Z%(wdnwcip6t*aIT6"
    b"{=RmD)SpCqPhyhj@#6}+weQPLFa(8=)kO?!EOY-n*|LBtZc|U>AzSQpe|nBHGN3iySQM(OiwX`nG)FmI8+4&~haz{`qwC!0v?T-2"
    b"7eDU;J}4fU-D%i)kg2{u-nLzlmQvere@0}z3(tLk3~T~b(y@!FTgJR}hm&5A*@Lhic7m6a`+Mc3=(Y@Hn(#UQK?MI?N#D^3fp_91"
    b"owAOPR+n5}69wAms__N}rF-o@kS}!4u^q-eu^BL&wS8@Lj!#M1u2p6P$SOC#m*5$GywZN$zWEFus>@K^8x4@3N<7?}e`jz)B4wiQ"
    b"khY)MHzP;0bNG!luq;E$4KET-oQTKf271-)qE$EkU)a~joDGU%K{az~cwDQha~2|<<dXB@Uyr{j(gaI=oKnZl{(FQ{hNlkDd?6sU"
    b"Vlcx5EMS^mIKVS4PxuQ)$$)*|d4;qdxe{l=z4wE%(*zg-mMpH`Vepg%Bls%k4jJL-nLJ&pgTjxY4aZFv#1`_pWUKpkO+gRg9ksz&"
    b"_he3BrX`e?*VI`h5QODOZIlAPV&l1nch<cr`A#y?wo=P~eZHy4g3xyjs_~`CXiZEZ1F*5M#`tE*o?A%1+Koy^Lbm+DE<c>pGN(8o"
    b"3^HRWTSBJfgojpOSe%aIP8+ijJsQ;7POoKs15GqS;G*P_6+GD@Q~V5@_HC{aD1NQdr!Q;aE0v1?f&u8nbz(}IuASxPd3i{>Mj#45"
    b"=ROVMvdf`svWvPS#H_9p8C!MJzmY3{*e1If#z<}yIqBgYfEzCei4#v+dbjFp37CqR|DVEM7TLmr9}CW`?c$PhKTc;@>ZBFU^iWpy"
    b"QissQ3}bQ2m;vNi;E`}g-IT&|!F+(ej|>b_N#YkI&|QF}C5zP!xMI|!af~%)78>Q>*HKT$UZD*Wm*vh@({dA|`_S$g?z<JA0mTIg"
    b"0T``)>LD@t{$&NC*D`2KojX_DWi>lTfQ@(n!mz-fASs-X4~RmFj*<^B80cpyO*foQ>?Vygw|jL32`&6pj5ddTP0mmJ9*DL#|A==V"
    b"@*S0Ne>Q&6aR**oiiF?kmCw@fCYE1(i)Yf3L0`p{RkUMNBCSnJAK-a5rA??omvkC3qlUer$R4Jx)AYO?H7rUpvgHc9SWXN^B825$"
    b"MxNuN&o6S2SOZ3k932>hGMcd<rF|eP=r&V|uG~bdUZ-_`gx~$C!gvXaO_wR{gr>|A_}i#~jAIxXP|n9*4J0-^CbshWGodJ4T;70D"
    b"kLf7reOp*}Sm3upjA9Xzub173kdeay%z9SI@;|&vr&E2gSFR&y{o@f*D`;Tqo9az_#3n`fN|PSgWg_A|(fZL<9|!o*ZO8)!WdU7#"
    b"j;uLEogZ-0le}PahLC}oI1lE(uTOC>%qkwd@G5zb=R~#Lb!O52j{!;#QS_IgQ_|kjG>*#XqG8`ZFGv;f&)jf~7Eu*n0s*-HvqDsT"
    b"*Kb#!t(U1auhr>)tA_Wpoe!}?vC-lE|D5;dI|TpaH7!dCWjPcRQ7)xK_Dj-B5kPg}UPI&KqnXMB8}=W7`X?*RO*>KM73XEvY{K?G"
    b"@mHqn$eh6E)`j{K!{dTc0D}q%yoWh*KZLmdN4ynzxixUJuB=TfMl6oX;i?GaWMS>1vGK>-2=Uzd#^P3a0_6Y3$t*q~HLO4dghQ(G"
    b"WjZ~zbUn3Wal-64Wk;gMR&3gmxqgclut;1MO4_u?@#^NJ1bN*RFM9HWdxUA7q@X6{4<167fc(xuI0hI3jMwPdmUJ1vb+t(C;OEoy"
    b"zI7UgT)_DwaU9PcFO5tu$zEq&EynNRD)}yw3wJDf`)8g5giAh~H-3At{_oOO(<GqfQQ;Ud?{`=G4KRPC96$Ce+Hq0A`1q651Qc9g"
    b"y$c{*ndBBt-+cAc|MNU4NKj}XhYmQV{_*ziQhdgeyUa*Ic1u+Hq@dV^Uco}g=R!`OHnS0`c9)%ig$4CoR7t6YyvI-GAcm^Esgt#K"
    b"iI}@Q#76!q$ct-@1Qt^(g<Q{2jbCboFn{JDMAoRQtaKZ$ims~Kyo?W$)pPcg5h`8?b?bygVE2&KfVdd5H;)w2(WajkUdgC#0@SD1"
    b"&X1tl-k<Y(2gl_wIYYD-z+4D#3J(7t@}kZUyqQSr2cJ&HC<K3{c^r%{h&GQ1`q?4H7L?d$-xf(Lt$>v+BA)$KH8WUGXOy<`{}Iva"
    b"er%a+bVw_@xG#>!iS#nA!1U@2#-`!tQ$EZa0{If@<YAT#g)&vhCce5<>5|f&-e?uV_c8-IHy$;r(^SX}<7)Q(>+gi=^ajgFE+<F@"
    b"P>Gt<Zr%%&y-RjLq;y2sdhF?;|6hv9OEaE<k6o3GKfL($n30O8gro5`!gSQFSi|M1!XH_mtSinfihuT}tuvop2>a<&b!%2Da|1rA"
    b"_Q+hEC6N)b{iPk$pVD)5%fuJ)*Sbh(b1g}Q#BEX>^ccL%U8(VM$*l8spit+ti2A1yZIDolal`^<XOIG$EOO_a1nv@ZbppX49RPPN"
    b"U>Wm>GdzWy;k>Rb-8Tc;z6=HAC<MFj_lfJ70t<H`iwzL^FiEktb|eyUnp&~7YTh}Unnro2kMwFdRMfNR%HD}V%#2-o&tVnR^1RAV"
    b"P+Eb0EWa-WrWPJ}5^`@!#OJMo@Mz^r_;0qO@s9+nxO@YhpO{*!I^-m%wfhMSTQi?+jto3)iEjDjWb=W-bO!R<!O}tmcOq&c5DDkc"
    b"&+Y8vIQK4Bovkb!xqNb6uxC9fZA1=rq|W6Lb6Tu1IZ7yeYI)ZT$DkU`4Ud(~If%QaUWCBRWhTj2S7aqsWgs~4g!vH%%vo2PzDN(O"
    b"8A(x4)ro?{k|6BC$V`**)VCG7nJ<-Zf^evC=fdKD!3t!=^=T<7Npa}Q0;4*onXU8XcFnP?wnL|Zc&l~0vTp)v;wzb4l$2LJ-9)md"
    b"r5rg^`dYwKV#G>_Qd0BBA&WtAtycyeYoZXeSfNO5TvWwjdY)As@CiNNfa_<NLo1%&86))$(|#wzV0G10Z@6f$6o_a#bJieA^X%X("
    b"qM)wM5c5(srKZ!(XieILLS5_Qv&x_I!xrL2zX8tW8eEj89k}z@$L}IoM)@qZRQ7%rQw!?ldVlZiC{!nro}ur>FD;hhue&$bvoH?4"
    b";!m;yj2{gFfwG1xNIDreKm)=cJ#37(&I=4~^Z`lNB2_*=b^*zGE+HB|)yB&Wg&yQRrJ()b9=<hsR%x?B4S|0jVc=N71BH=?KECUE"
    b"Y<mVR4v>irF<h1VhR6Ahlg|2#v}Q?QiXtvA6WwIWy*!-IhtJbz6=<+u1W|>bYt>d^o;~^#Kp-UP!Xbcrw~}XgFdEa9TVm@i&zGGf"
    b"Fc?*t6xz<!*4?X7@4nD-u4a`tf8mImpRT*DM9)reOf`_ONXtpv1v6us2C6cS>cE|GOFCr|K-g(5CVYawr3!r=ColC{c(dej(l*S="
    b"*%UnjTB~wlo!82(p7zmoeIE1^K-NU3`qGD!X-6P*Nvr5I+djmE!eZ&)%e><s0g8#coEZ12;7g8}I#pEbav5#i^gm5CUQ3=`%NV6)"
    b"1i|0;{cj)?5y)r9&OgJJjVbNVN*NCX{2-0~bQIM3sc0&#UbIRgYq62Q@o|fm;0N!hwt80QyhSYvRL{L-9dIyMFu9>@8&#ON6=t{4"
    b"2A?14P+UjnF;A}7A*L68&Rah26lw<3AOU#z&u3)JkpTs@Q}X4a+B;^M3m#M$RTZJJLooKM3B<r79ISiMY^+ujY4fBM#pWYN55wMB"
    b"hGbty_B}oS_roq{o+RxVpYw{QZV&>A3GYk!XgeBhG0_Sk^o*QVK*9;;JUgw4kZuY&Xy83~Ya;?+Guxli{qDnRk-DNt+ha5s&-243"
    b"2Os{PZ;(>A6t96%TCC~;4#QxSRbZT)PuLmU@nkVWI_W&V@<I(K&2r9>{!kTJ^TnUmr`VQA(dm2%Ds6)QgeHDVk6E=zt#R=3!Ls^h"
    b"H|t%mstI^bKs!J)L0%|#5b>}X@Zc|Vpk?*daSH){<;|g|veXW)n8V`1RMg{})Gfq1El^O7a6(0-vu-81ZyuuL-9LcU)17Lt<rhtU"
    b"WHgsrt~vMv%57TH^CuAJm*drW>&neQXM=h=4p)0Bx1&ExK)a?mPsNNl9f6W%Y9_Fz4PXWF2_#6+VhGOZiyK_SFK&f4t3T!_7O!g?"
    b"_cxM4lX@`BL65ng5H4&tFSh+%?ElgwK$e_k_s$|>&<r#>DMd%nwEconhxN;rxliUwPLYfGk$py{bI~z}X={`8@FzB6EtNS3@e5__"
    b"k^6OrNtNIouzpl2(NAG6r1j{=*~+qjmHC|$@?SYttZv*g?y>C6#!z!23CuPu7)Vp-Yf~L9V|G?0(POCpUAreu`!1ml_=*>1>f6%*"
    b"QGylsyV}fziKXPhl9||S<hPjLnF3!~ApITEryXYJeIamQF?ha9h^?IJLWa3h>n0BvT@qS`hQRPIh^eqHm3(dBuqdeIupFUc(A5uf"
    b"$Y5oY@Pea=Jw}!EYkf7J_u<;O5eZ9bU|`csmvNz4`0BygvhyaW{}3>4PB_SQ@&^(oXizE}s&pcse}opKB)z{H7Ta-&c2Bv52roK&"
    b"_7P(E6|uwcWUlPdt!E=8EY_^D%mTvO6DMI^g(oJxmd>Y9N8(DEfRZARR6U;GgAUOWF=U-WA>={<AG8dip_w;LD*S1jA^lP>XCoD-"
    b"<<f(%R{u)tN6ruFeNfR*Nhhm|*nHACk$M~8)*8pf{aal%Gn8G=OG1ns1?5PK-bo8~aW-?<s#2e0I8gZhP|FA-?C`MQ-NbuyF9B+("
    b";ek<*gg>04_8cO;HcjesBqqL)GU$Z}*gBp+3<(lSGD1e70xL$On;d^z`l7}7%@97UQyF}xO<X<{I}^2w5dbDEqL`Yw2dnl?#Mh%k"
    b"<T-?XldsTi6C?4&bH+m;8bQM|DEr_2?={po+3x-LhMh$%JKSe|SU*y4<G%NY+>=8qrs?&j{EI_nmxxIKKPN0Q32r3_Zps;`D=rcm"
    b")i^mB4e3LJ#K*lj8V~u)z(+Aau|59)B}i72;)7d4iEuO=t1)NpzLiwM7@q6cYabO6T)Y%ughxOSArL(nXT=7UGSBU)MDwa`iq>$L"
    b"nsw+k;K0~V>q}<sI+Z#l8`J=m-cEh+qmdU^*wTJS5vukOoh`*%gi3J%GAmG5WUnnM*VG|uNdfr&^H#xsN#DaPlhjB_?@~bn5gijz"
    b"5{Nz$98+8X{gjk|pES1f?wSr!=i=7V%ABa|F)rG2Z-Dw;qV^b7UT6mMl;u0K-p84Ul-i4<gJHh=6?eMoSV|sQq6l(gELRvUD|<Jq"
    b"O{6dQpkzSiwGDsfeLL>&Hs9H&AD?SUMDZtLV0t;{0j7>JI10bscZDK{cEvR9t(gw#wh=tV;?|b-lB#4{J(pwA59S+;i2CVz-`C%h"
    b"i7)AIEfV20`Wh+5eUf;boSWdXRN29ZVZc}P;?BgJaTnP3t;CVyJ>B+W>sYlaQNxkTj@Bb%XqiuE+~NLBeK7IKh0Z_HbGaF}K+Id5"
    b"h;RW_>P7K|PZ0Dpn*d;Oe^7($(=Z0z?)0?FeX<hKBm>5}ih!yoWXw$+`JYC`ry$ldK-)MRs#o%9J&jmiG@W~|(?-JznBkL>;#*IW"
    b"<Njq!OQC*017UOXuy@OY7a%x3C82{wR>esBDb~2xY_Cb8&!I9I6JWDR5#9^J%-ccz5m~5~t;Ys6#tWQFm4Ku3Cm<5&7+wK;TND1K"
    b"Uvg|_o64(gG;`(FZj13L=s~=I+o~u%RzCjdk0DgV4s&j@1vjA^?czbfENr)zL%0Sg$>>^POV%SaK!L2u!o0sz=W{m~2Ca}6t5q+o"
    b"2@6-!(4Dday&5I-<Q99FpzOE{?b~*%8Aw0mByzGXUWBpFDemmHzkj1N`<PrNgUg0MWsc*>6UIWx{moXJ4R?WKl`^b~*``@C<)lak"
    b"(lInY^QM~@3$)MoBW}sl96puNc^rITmBZt%)kOrob<RVbYCO`;euT=1w!J9amLup&g#LaC=+4v}i0vNz!|j~zoqz2FL$@jr*P_lf"
    b"9_t9)RzqkB!#ne~SLMpNb@fUoTcb&}%Tn{Ch(BBI7p;r4f_NOm0Sh6RSpEFEAk6ABP(Mbbz58Ntri<n}mRC=Pg+FGjjI4%gu*v$g"
    b"C$WXwmm18?ck$r1#aUf1DEtdKViA)PG@1K<Ev1)G#3K_WO1q<IJfBfL)2pcq1#meY_OXG5DfP3&<$JF!B=W}x+*>m%1w=n;QBlPN"
    b"uvFn|XQ1&K%Ncigzz!L<0Ga)e?kd;op{)@Y=_6M%js$BmL101{9`7~}p*@KYkm;y}-$0C-kW?8M(P+?*+4x9(m{+%+W1afR4T$D#"
    b")|RX<9K0ZG-;e0u>EA*Ymo+SUCdmK>9$t1+92v@Yd-AW4=8AM4nrFr-Q2CwmcoDa&eZE9bNa&#Y<mGzWF3^9Cs@drI9nsGmD|0hu"
    b")*bV4k+fW|E~?~!!;@Ur#HS5S3W4Y}Rk_|4J&RZwj(!yd`na^tN~dr04k9)I{vHYvBZKllHbHfDxwPxNka#UOHugkvMBcwdh>=8h"
    b"9)F0+PaI(>yLrv4Ea3-{OZ<UkSy1@{EY*W-+E=Q5`S$=-(aM>b2%?1aYRSX9q=8sKOQ(Gjs!BifFKRf8R28gkgOX8C=vy?_5R4~>"
    b"j@2n3;Xql65r6qQIE}p`VUOe2H}kL8@Z5!4j7}-6cm769W!y8!!4`#7we%C=esjgv{ArQ?RXPmTC2lL{{m(M_;-}HK%1?0a*ykt?"
    b"b+h5PnmeOHYCx_3_63J+erxcNy9PgRexnBvyZorWcnqWjxlU#jFwergrE0t8v%(@|44kAwd=(M27O`eI{Vn`Ok=)Sx?`Y?r;2ipf"
    b"dB!W{3d-_{@eX8-rSn*|91a4^AQU2exb`J|2UtS@b^$2bEi*YpC~2q)DOZRnrKfy4L#w^NTE2i)c5$^jf4hVfhJ1>r0F(!jmX$nY"
    b"05(^I-6z^q3xuMr>NS{jy0nL-Q4brMm=OwkJx_BjFQIDLk#{h~=3m`g05xo7joC-Un&)c=$dKM$SWYu(1?PUre2iLdu*qjp>a{iP"
    b"hA>@}>Bhb@B48RHsrM3m^xTtSH_&U7W-@F0p=;kS9qOC}g8ZBa$Jt-ZL`=}P3>awh-BkZh^kEe8{!iW~18)^RpN6r|(*j&(QJK!$"
    b"l)EnHm8p(ie63r9Wq?y^<c-HGB>)Wlw|PSJO~h7lKW?#e&e<q6T}Y7@Ueyc<uKMJGn<_?QAg~-v-V+~^?efh64V>7wyyzR<l<~v+"
    b"!P04}11gx2R+D`$7V@6Ce$~uAWZ!@E^4|5>@F_%rbmlADhhba}AX%|`Q)O``Lw%6H^G17bLZ)L-H;DVBA$bF-t80vNx|5l)&QVfx"
    b"=J<w`tXZ;2Xr8fav#P)zI&ga4rCcdG5A;Q4-S>%9wN;8TSx;ecO9AOp4V{dLxK0L>oAzJORLKOM%Rl_^@6ZkDy?)WLkOk_2PGQ)*"
    b"(kr-tDebF&d;m>-$2=rNul+oCD~fkGDFRi<R!I#~;oEeXh?aVt%p;5%>=(S)Rb;SZcx&zeY|2QTFOfOp2c$H#U0)%^OVu{u-zB1`"
    b"uQ<iI{++UT022QLDSUd{G-YFNgQ|hZNgEC!_yxlhWIq6Pz3UEa<}}`5k8;$j4jmWrC$4F~0!Qyym-Am8m#=saVCeJ36&oAxScqL9"
    b"E2_0O_^4(43U5|grQh#Mrs@j5a1aU^qy4D{a7(296L*f1TB_r6%tBd4gQi)79Cb_FeX6}`7DCwGgwIYfJ8#0go&B?Z6FTS7g0Me;"
    b"s?*lq;`7*&XMUb&sF)W#h2f<NnzB#}JO71E`cTV5gHs9}$yH~cuk4ucn%?oJe^P%XPWWg|Iu93@R^*0bgXD3bMlJK<;U1bgoF#ot"
    b"Vh!Grx;Tg(o~^<*qE!qr+mx238ey>Jnq4$Y4ZNj0!?0%0u+fEP;V-jikF(*X`qFLW9E7LLH2}^2SlHvOv~XDAZkh%ZltM7*r2rQ`"
    b"G3$`uBOid$&f)GFG&q|!pLO(nM)p}CE#+B!9tP-|F~2F5rPDZ3UTdpu+y4ES9?I#Xu#b~Zw!^wGjo~!G70zB6S5W<Hv<3g!nEg#u"
    b"nN4(A56eUOy`4n~I0Z#&qtoQv<b^(rM(HFbQJktbmQ9m6ghSNQYx)%}?{^k(jXSuJ=v;+RAfQ;cL~$ruz$r8ffyX2WuVHvIA|is#"
    b"+hZ_^k>x0B`)jKEW!v{i2!?sQt(DN`i$f$G3vY~3PtNJ=fbX}$k!?n~3+)?9<e14vAJh82rJfet9@uL<=Q)rZ^9#|%g+$3v0H*Eg"
    b"JX}Oy;B`tnG?fZqadTn1ytg@2Up)Db*_>G^iOG>KU(#O@9^$_IY4eKYY9&C^_$>)7gq^nRvXU6x!R`7bZNPIw_RMY+5}8P6nb4N@"
    b"=gtp~1X^)W5-E8k>?ORvQjJ>j8fz=0&l(8q;Qhc2_yPejwU*j_VHecrXy+RvM6&{}XqA4|5A~~I_jXoTYk+Q!x`u^j=WvXcJ=1Ze"
    b"zViOYM(lBHo2-l`YkX~u3i!izSvSom^d7FLOl2xIu3lKh&@qi^S;byg5hga;9Uw}?+h3`p(#-!5*uyg~X|eM@pGPoYPaTL_juzo@"
    b"7C-ou-1*r6MFo&>XBwoUB}{k$v=W6>)C;X>#8v5GRCK}_+a6S(X>%#&v=P7Bh+y<Rgyhvo@t;Pb_hgjy|3tpgwIE*8Jp>_5Ca4a~"
    b"qj|wT>rQ1ceyCaJ)K$~jQ;J_Ze}p9OUB5M12vR~P|3CC>i8m2Ef3H`KTgN@r#E|G8Z!eBxB^&JNe%aJD6p3>yOx%WNi`hW<!gVh1"
    b"I1CgWQrOj<j9nyxt&mNv#Fw?Q!0u!>0JI?FYtptj{i_;+K)0Jdr(f4(uqTW{S-pzi-{3oo<m%>bZ)o_eYkYF+H*gCcE)vWuHzCM3"
    b"c5ox+T7&q?8|<idE8_AY(t?rtSAW=d-<+tZ>$cb{8n5LKJ7@L3iiTO^Fi(AW!l87e%S1QH8TE*UX&%N)WAQ`VW^L0(^xkOmPFEgK"
    b"1TWG{PEeLVOo)oz8gEWB{z){2V<}y)M$DOt_KiM`WWJ`3Kc(_IxI-@cBbFNk1^MHzN8bVcmn}E+PY1vxC3Yv9<C5eJQ06m<Om5da"
    b"uI<Bdi8GwSC%tRiuF|0UBr!pE?_++`Uu2rfFig7qUSCeKHz`2B;F?!+u$X>s1I7p0OexpC9F@VXqcBXXS<rSJk?SWhTw8P2QrO{Z"
    b"+tJ|j#NC>FQS=_=!=4O5)S{QMddTh<U8b#hTs;D)XW0SE-jL&U#oIvN?gvun{nL?-H;}+WmN?BQ+b3uC=Q|}EE(dSuu+_F~k9aMo"
    b"LH3_SBIz!`r5)&t@eJaIL+53c!+CzkqrD(gP8G!zvL2rCK9*(pMYA<oORm9i1ZRam7l18y;z2fr7u{$!VPTOUL_-1LrS@>{1vhg>"
    b"v*}()ynGb88~oe^m2;S8T1oxR5Q8LwHF4^cO9IYw-<*nPjciig0UkC<FwBBPk)cc#LAHZ8YX58kQ9Jr>E*I`u@-yCjkT6Nq(ZZAK"
    b"`AeZfY3c-mH?yhIE||xQETmtJg2P<f%F+j?g*=*%@oudY+w@*$_JUDQ^$A7vYv5qsoEhA5*(IpvyM4Btt`v$2wCaS~9M`wY_~)lg"
    b"7)8`+PIE&hf3R{bX>A(gokTh}&~UiAFP&NW1A_WX^$AyKx%^%ci?^?zpw)52C9-Rhd)x%H8TR#R3di>^8HW>x;Q4-ga=OD8WiVhH"
    b"z@FgsXwOVt`toOrP|%_?_J4OHqz@d8$akk*F4|!C7hU;NrYkj%V|Qu(DZsD#CeZIZ8acbFbmvbajFRZ#ScWoT%)BCfbUh9EeE97A"
    b"aBFJ6D_;2GHJ$K_)JWlui8*JKi+q&rXHjyN0tlM+={rr$)<(g;aI4wPck9sC%!O;R++lm;p6-o`gxfLU$*c8zI>?h*xBA2izuZ0~"
    b"h0P3lxz=pW-cG1;P_Mq}9)di{EvoC3)iI3v<x1uvQI(RN08@gX(Gb42ddE(YLDCCd?<rnd2~ketu?O-O0D@Vw4IVUU-a{96c?q1>"
    b"Z+6y4TGRB%XbFVU*I4C>dJN(#GcOP8s-{&|+U;u{G69E7-(geeigBVRqU9blPY2U)E{<(#hSV1nj0ra(O5n$Ib%?qvF3I3VpHTvr"
    b"wEDTBlhO&Q#dqN(NT7piZ^zpCD?_Q~Yz>#geWJ!Y2DIhQbhxl0`#XO!47zRxo)C<iYWrL5|FToKgfTY-x+J_be-7|Sg&Yrzm)Y#K"
    b"V#sHVpAo)9*x6ez5djxYzz9zImSwLKU~qBT-LL|sU9yy5#mW0fL$$|KaiuA~*^#1*e#frgdT%dcw<S;p73E=e6U>;}^FFrCo;!rb"
    b")cWqT^k#;K#Bs*=R+ZY<%2}uT2<Dz2)=rA?FIycD>?eEvq+$wo*VNDNLtc9i96!I8&1~f<{+43-o<od=Rlw3m6t$;}V@;Ay=Z>2k"
    b"($Ji@#s;T3*49G-a{vw>46mI4Z4ZmhV1l!&ReoLHGn5#MA8b~p27k8Q2D!862;GD3UC3J`OkCT5hNz&R$urC|OJ<5qDARJV1L>^-"
    b"oV`VE{)O;1oeIa(i^L(VMZ(%wXku;j>FH;~uqanxlzI%Ql>!8};(zp4$uIeweeWGV{yhS2=iN7R)Baf?$BSB$n=YLFI@{Tt45HEA"
    b"k<HnMzZ_e(W*1#a(>8?!1r;E@0HBJ@t>YzPLRfgG&79!sm>w3ZIo{lI<#B1SSuWa+oL3DdsYZO6Iu{n7*E;;Tp1%BB3BU>{!1~%x"
    b"<ZH<zAn7qJ7HBm%wsRD&QH7jf>BD3&(qibobrtOcV+|5F%)9<8m0Rd?@)aZKqs9bd(D$t|n1jL2N?;#%G~+RouaT$FV=+``mk3a!"
    b"S{1c@Lf<$HEnoF`cbEn*Oe63#9lNz}=n4v*vki$2!82!u{y@3(@t998#IWP$a8y-#kv9Z-6BX;eE1;K=0gDEm*_p3tZ~vaXi0J>@"
    b"Fd_fThRUKb$jsUtT0q&@X?Wbr9CbbFoAIVhm=q53AjyEvenLG7!=%N4G1}7`d}7f5D0L^B=Fr51AR;$99cCNqIWRV8%52?dd9vEP"
    b"B<Z=$a}MJq!ma2kmkn+h+#vr)IC=k)T2!~&qnpo|N-ph{s&IVasq~@m@O{(yK92t%=Af3;gG|8huO)PA)b)crho>IAT>bkp%q{|Y"
    b"a+!p{c%+$kg>V^do@(G%(UzKcM5AhghD-Qc`7B@oxK_|SuvHF<<`9e?^E^T6^*~~)JPoKw`!qhqJsf4HZE2!1SCpSEX{T>=8kVtm"
    b"vlA6)YE&!JkB^2^{_3fC1vdJ$p3jR1#GJB1oP+ofk3MAo(xzhw)8_M^Ek1TxmHR0zMt0!N&6(x9f#V(ZPclf=#KOW3Q0O6bz-44u"
    b"{3}8;bae5EAhC&3x+#wFV^9`2PEQNIsK~9FIVza16GQE?1d@5fOwBXu8}q5`>2?=@=U{4d+^8x40dIWbn24}qtPmK#W|5{A6Mjfi"
    b"xt*h3Niel>BbsSUC}KangR%|^np}MlX*nUWq^H3;UO^m#;bC%QqFxIJxzc+T6eqXt-jS7H;FEDMgsY6hZ$nHAi1m^={kli?VT{ZH"
    b"I!WX%9P0yN#D_KrBVuZFb_4iCiZ<6f$?XpZ=wpIFckzpIRzECEHy-vB5-XW<X^$>7upShnTqw&t{WGDoX5rNVZ^-N3+V)ZJhm$gg"
    b"G%mR9Ywpx;etknSYc8;~jN)32MPWvLL{G~t<TpUvqaVUIcPoO5$sVT2=epqLX?#vu_)5=PnN>6c)1JdJ*Q8wN^H3LWAN4(Bu#LVF"
    b"x>&k$9ij$1oVH&`X7_Y7=gm|-)-v)&kOc^?AjL6ESy;E~Op4t4K)8s}gI;Lw1eZz!Ueah46F`~ay!}AmTK2}x4<z-FTXzo~r%FNk"
    b"75bg><`ru(vHhAg9&I1!f(^Snf&u||vJ43_m%)%eGs?blnk55uXmJblW*6BN68$8+=8KoGX34nXl&56;)hZ+(=!w;Bg0J5~BC(|c"
    b"G@|zo&(YMP8K%rQuvz83%#yY2e5sP^2faE~FzPB0bW?`74t9|MI-Y3a_U*!lOn3XOZQ$pU^1t4Hpay}iBT#}Pr88U8lJpN!4b(^0"
    b"@C|M2jlh*dFanObTrjO0ec3;-=moQKB02;*-7(?%=z`7PY(6_4t1?GNDZr1IKTUJ62ps(t(RV7UaAh$Jk;G@S#NITlWtreXH3NQi"
    b"^^#HRj;=na;*p}LcDR*ht<72S)^lXH^D&Go`zz$2r24w*a)bZjPJxUC1Tv#h>RYr}KUr92Hs0V&7r8pjkD4Tu(6bMW;-Edtb-tNt"
    b"hE1<hY&&<Fl}<!SLP^UqNtT!}&E2pj)uXN!>3A<KvC6da&HlEK#1deshx3X36MPVG=(?^GvNLBSNDK;Uad~+K(qDSa=>`YhIRU}k"
    b"t_HO$1~T6Bd6fVNd>AoegL7o9c}f;}*AJ?;3CHT3Se%<5(}h#zTI#w?oe^X80C6z?Ga>L%y%?MD_Z3P-O_$=WEI0a7T<i32y;Yfl"
    b"hKBiAS)ccaap4=*FEglO`Zu6mYqI^E!G#4&tjxqEGjCy2IVL!q7<AQt6wam@SC#797cs7A=|nj99Yi{ysOW5m9nAKey&A9#pm5#l"
    b"B1Q41s9K@C0iA!-UBnl8JLuSttO>~S2qxwY`wbF@ak<pD)DN>ej2nOkysO%V-f<%fqz|g}L%1YgB(R^=rE0sh-~_+TD{wvjy4^=a"
    b"8H<v+uHVQL{shE2q)g}(jBAVDycnh|M{qDF{E#=%6+UiH(+Gr)_zZlvO~76s49CTD8TErwBLdxD2M4Z;7t%-Npf60CzF@*vqch)>"
    b"JaMXt6c~znUvN(Gt_{;C97<=e{G`p#!(!f0md5IkMKk!H-F!aRHvY_MO(x%YQKmO(=o2&<ODoUHs9-u5m;-93^x{nGPjh>2zEl~`"
    b"zSKd5JJ3J=;Yo25`k}fNh`D9w52?0Hl05CRM3sJfY|==+T{}COc)TT=^iU#*_V?7eooQv5U(9goXy=YJu8#}AJ>w}rQ{U-=4gsmi"
    b"!xOQ<wxcrho85Z>Wt!11kU8_BQ!?&q97?Ehc^k9P5m1%qRcHZ(pTG6ioVzT!UiK0g{RVQrP6;(>$}P5R5(kl!29ZbgG*eZj&%^_e"
    b"Pd^P)I%e!#X|fEayR?DZT;*p0sH^F;!E*9vc}o!-qdC+fYh4!&7FvTusrjkiwDUttUu%D$cj!V)vO&IRXoDm^+5y46^;b(lga(mr"
    b"+jf)rxP&8F;DNoEmKa=`C#D<0oz+lY(@~;S02wg19z#{<Z~^K6XLLUS>h(`uyL+$fF6%<ZHlq#@L(eZ2+6R33zjOOKYs=_JA5%}^"
    b"%n^{pOJOth=c2gJ7-o%UDO&*gxXsa(iO(MVP0<oyVg=?k;wVuwtpQ-(4m>ts{}Jkwj{Q_C;n0zKjEkW<@RT$Y9Zy5RA1QT(`!2Sg"
    b"Z5`QCu7BB1*J#CP+>{3U%25D@;rFq0$^A4-IU}|tDt%YqJgVyj!lpyW>};A4Gq<11qZEhZmPc2E#^4=7W1Kt}m~-=`I6^Mo9C4%H"
    b"iC0TYF$3V{0IaYp(0O5|;$1>QN`NTFdKZ_PVyzjF>9L=3HA*O&5;N(iP+-KM_;q97VL0ivu_bjBftcF=YN|lGK2oW<9fsq@8}8q7"
    b"<#C6~F<R>$?%Khp=tI{v(|UvA8eu@@k9`5n9F}NJ!fS443et51V>Uo_pw|7&ovhb<O#e(z>_LIIg*9S1uB9jEq9;8$<x?9cDgci0"
    b"UfEA{3ZS&ZwUof<xvC)-uo`tc_*G4$l46@|bKXhnDpc!fdk6Cdev)va2$}#0%q|Y9jML);ym=-KA{&{3p1Yghuf32EqEvsC{KgPW"
    b"$#jP#hns~VZ0`)OzeunpR7OrE3!7Shv}ZZ~OjwOPAh`V`GFIR{GFO#O<1?uDg~m<;7mysMycc<qZmpcLS%g$6wr=r&XUBSji48k*"
    b"#z=>&)SR;8TvP8CDOuBg!L?Mh7+u%4D(sp6$xP6vg>ohfe9mX?_~5vG)CI})@W^P<Kza|>%elyt5+L=v6>wCz_L!{y=HQ4YrOMTp"
    b"-~#*!ob@Y{r!=xZj5>Tdrfba~B;Y|RS)Zx%tRHM!{*tnNa0*c7IxSXDJq;j{mU>P3Eg15TLX8SwQAE%>l_Yhi1~=hZ1gdu6dk|TK"
    b"L_VMi8+Sq=CfYjXP8zLSblC2+hzyG9G3ypgF=JgFTEHnPdh$WE;3WDCUh@&>RXgQ@Ui1!MXUJ-Z&tsHtC}}}F8+M%c53JZ#W;GXn"
    b"mM1M$YEm@w#)Fv|;cgGlF{yp>?!bvAdxkiMBakFrj8J1xpoF)pk?%}FZr&ShU4L9(&!jq~X@s#vjV_v>2{+Y5DY>UlpFl7+#h^f3"
    b"x%2{$k)j!FyKIDX{r@3?`T!FRK;WabUPIU-4AZWY%$d839SNC%H0Ila30S{upCOjXBff33CkiFc@aT1SX$2EwGoQ@iEB8u6B!cBn"
    b"D+9y)6qjLXZ`iaJc>V`>sg%GNB0OE1j{lBwlTU@Q&b2V%C^Q3|g-vBdFYILw#O8p@M9S)RlU-)A$Q$wE#xsUNj1!oq);$exq>Q@4"
    b"wU!&O)&zy6>28XgtpUWq$XXRrBh90ns?STA^w;ah5}kXK$FsAKeUAaCv@Slg-k3*_EW@F8NyQy|_XbpBvd=;R29SbZ74gS}+sK})"
    b"Q}Vuoip4ZpICl&Q`UMat{GquV)sOzXE?m|cc$%c!1?4@N*)vvYM5(?WDx74arABod3Rnmw38eN^k*rx``I2UdC3}AOFS1(8Vz~><"
    b"CcwOZs`3E(&eb4?8ux##yXD5BWFcuaxxv&8piSg#TmVE_Zrza=$tt#Uvo<Rl*I?04E0s?w{IVf5>OU3dIT8|i%yPOZqH~zs&2cO#"
    b"F~0Tnhm76Of&>i*QdM<(T!GKT4{0y-tYPPnaUa|V_iyrd#J3L_sJ`s=U5f4lKWSTo*WxRMjM9!tj>0N_<FhDxvcWRlnjCvZ`9&jC"
    b"tqFt8Cm(S?MyU20g29lBKQMjFcNW390x?L9?91zxKc^nd+h8X}U_cEJ57c`%B>~E2C`f{ru&zJ%R<07erJe{wO5=II3_DkGW6lHh"
    b"LF3W-P2CV17~GzK`><CH<ccitN~O+1q;(q6mFQyeUn@O=iRoZzO?SWH0?%~=FpO5b81|oI8P7JF+MSe#i_cV|fRk3NoX_mAsCp;&"
    b"3}t!C0n^T60bd&x8;Ax}F97IMdsf<QSSxY=@%g=yT%GK+D8+?QZN`j7F<PL1^Chk-knLo_%P*+;zN?P;@Zvg8+_vMt8Y1IV)4<W;"
    b"a3d+Qcn%4v-W{j=Unheh?*GM<+;-V)%0inj{GKCEtuw4AtsWYn1qoC=qFdLoTCKMVs%Oft;it8~&hDTzLE)*>L-Qd6VAa4Q7`pD#"
    b"FOMRl+Ec)umvh)wMmM;Ss)<pBL6<bUTbN}w7WNc9qcwZ5K<eGhRN;c+YG;RLyqb@%p>j(zYxm~@Y@SUJ{6S5$aFKtGJN?2_t5DT1"
    b"Rwm@fNIZ=9_ESas0{l@oPNLyb0f-AkVQT*0c%eM#H@(*-j~wmxhLDOd(7%GMCAdpkloBA{xXH4LGb2#Rz$L!XDLvX(d~ZMFrb66I"
    b"gPNkOMpsSdI;6+f5*NK|HNG@rk4QChtcxn67TJWQsEYxKj4+#|C=&dYwENd2K_VshgpC;i{4XY{lAUeFO3{Bd=oakRWm)BFQ-*+%"
    b"PSp<C&diH%OOXEl)kPoI^sZ1M-NUso-!$+@ap*orGbuq(oq?SoSCLBj=@)jtoJb#Ln^9ERTD+LXr9Iny6Np9#tU4to<KVDukqBVl"
    b"lwa#WVYnbdUrw@Yy2wAbDC)M{!W)g6)LP{!mjQOCLht$jz3ud_Vd18ROZL@E-8X<GXJ%{w212)paE7GXn35m0@Kqh<>HFp)VRo&#"
    b"JKbP1g*sfq{X4~Sg7Mixy;^N*e2Yu@p^d0RZ(Xdn-+FH8?#B)+uOpn9O7Z39P*18_tbuF^D0--lu9U^%li77tv*T3eyPtZJC#z8l"
    b"wV1NYDDXFHM2Ac^sXQGs<hmUItr+_k{RA^8yZ**-8c3ZW_hpq(@Ob!_HK4?eo*J~&I>P;jWkMWasgUsT-eYNrUjNG4z+O<^0eFy^"
    b"{f(TT`GG|J`An324=FRtwp;eWFXAPDlLZ~2Q+D&Hu;6JbtiyT2C+;eoVHxT17i!IN;1JM&5Y}2jI)i`GW`<yZ_Jq}`X&ocnCDzQs"
    b"49(I}GD~3eIzlm=Hw>zER{XbDhkXuzKhx;+TJy@zKEeC+<IPvH;gemtLo=u!o3ltFOkprVMbFg~9#0%9LX?QOaH-%eK`X1`x;I~`"
    b"tCX}f)9b})Rl5N!@}Ko~7~{_9N52VsewL)*a0~pSk=(2q1{dBQntF8AFnZEWS_HXRBd(g3abf=yzw6T&#8%a^;pwE>_0g7TCSd@2"
    b"k)kLP9|XY5E!)Au{*~$g;TK%AF?;t{3?i`m|MhK`$jD<{2@)3r-9Ts~Sqn^GftGxQ@1;MO=EBjwn4$BBK4%6MctnrOljk(j@SGru"
    b"cqziqJ+^0l*D9O)qz!GA9imu#kd;4PkW>b7$=;mn9y|(vYV(&rWwQszd)%nx5O0z6m@BlBk%@KG@^sdzzSP{&363CRpTMpIWDBI;"
    b"Hmg=W;q3+}^C*J`ln^d=SRX0bGb7T3Wow*Rv#j`JJ|=_GGpI2kloMq79z9NPSKu;vt*>|)P9CLt9}(>t$62ar)Z*#5??dsCa^Oni"
    b"aPAj*g+?lZv23|drGI22J-y`<S~#E;HGrnlP=27~&N#l=R<fwg1BKw3Mo6#mH*Dh}Xg=Et&vK~Q$2iH#MN%|nnql#sY0f?PrK8*D"
    b"SxHifJHMfsai@&pEsVjs1bDn#V~y<SYJ6`Dq&f$SB<9Y^<?N`INZ8Er)-YUwxigaO@fff?V?Aa8meuq+2KwrO%8-8d{2Qt20|?{e"
    b"S4_O$7e0K<Izmbz1Dxzm)D65I3K#K~qM-z_ojbJoI?bzGOjoJj)UyR$dRl2NCJU{w95LML|585Rv(ZsdOcNH#F?Metd4r!e6_SgE"
    b"#0C8pTRLPo|7+GIekluyWYq^ybp=yZIq)e2xqkQVRO=a@q(~p&s#F!Wvt)c0j*X!(&WQg`V82Vx4ZoNWgL}m^2Z+H#1fkq$>Li|L"
    b"?b6$Rb$bwm`Rq8NJu1n?(s2}|Gu6xo0@?v`4;r%m<u`&u(weoMz<j_4qlUzK@`~xZ*7MZp#i7)OMb2i)T>s!ntgk{lyoH(v8DT=6"
    b"v6;uTU1w7!zwo3#F<v~yK~^Q$Xt|D6tHk+vKn0Zo;fu~@kwF9PMXorlt8EdJXjWBuDNHh7iYAHQttPX*FFogDs2VhT3Q}@oz+O#f"
    b"Em_ob;zL}cvQik_?f47{!10+9^N{U6DRtk6^LYB-Rye$)kxG90N#JDSZnsIcb*(727Ru%?D%j?i%6lY-XZKB2!r}7b)|@+=TBjUy"
    b"I7{(J(IzsCtZdwt7Nal@qDQ*CW8mEB4!WGrLSFV`u~hCH^ep)Fu9XB~R4_0)EsO;Zp^QGE8;eG9zu}eSsf-na#TqfAJMqvDmn&Yv"
    b"z`IYVuX+R}=9E&~gIt+!@^F!R?9d(`&^ISuXyYrMCspF>IJ6g;3BYE(a!$~vA;+m6t$0Ja9_C=3{&wMfdIsMdQcnu|s809-zfNk7"
    b"v}$k}<1{`Ki)q@BF-~)3b*V$BoMJvy%HW*EIrG+)bKEUe4{o#2XAtdxyLWHp@DKIGmU~5kNk}A$8SZQ8mE4jGq~t!_R4-i#EZt15"
    b"Uupe1UhZt-LDukoGq3NP(#9Q;zXzN|2M+}s*)FR}gwj%Z%BY$#y49lcIgn$`?JeUQD!{=m;9bcGyD2kCCr8POD875ce0nuPr>#$R"
    b"e%t%0MqZ5KPT_i)x}`JM&YE-q!T3Bh#jsNNUOkfiE-~&Gm<tJ#o&3%E&(D<u*PB3FX*R^oJ-!rk+N>C!0}(l3=uGe$%qiv!%M;0J"
    b"kjYx`Gb!6bz!LW^REFG4Y!02I-w{SI)l|PvI_N4IuE&-HE)|t;2b4)m-@$cfM-JAW!o~}?-{f*b?*b^-(vL|5Di>AiOz7bqW<4*u"
    b"?!q!o=BHTLT8SbVC!2l*W{PD?bADZXxKBE}1{h@cS0GfvW0Se|3pt191+ssJz0X1Bd{oJn)?^P!w|;E!7nznQv~YoNr#4BQU(~-b"
    b"!$H@gNAHxoT#*K6KL_EH8A12b?~%ZL?Op(?<Q^ADU$3@Qukhy9nhPx(eWQcXhhR*<U{)HBdHXwx@9uS_6W_(VfnR#xl%o@twR!qM"
    b"yRfV63-$i#{Kgw4dx7zBIHEF5A-wo9kzkPt$(zFEP=nd4rotZ?wFNSX&GZgiMT}}6glNB|rDa^x_O~T5_{<Qupvb;Wy>H0-j}8uH"
    b"0Do<Hl<~XgS0jsCafOi-%D9%yd^tBIg}p3N07Ao$thWdk$MAq_Bj!MkoU1}&Y9Acbk+c%)TrZR}&J)Ah+mu#tACLk?KfM&vpT>Up"
    b"oE=mqnhJGO>8`b7M<YS!RGXH+L9Q~oJUDWrhl+QfPhQ*8cqnby!h3F{pihECcrEvTUyEs#=C898t`YS;$Zx-k`|;0UK0R{q1=F~0"
    b"&5Ccbh^?9gy>x|MeLTZkB8iq}O3{qKOOxJ=EMDs7mYM9x3n53o??6o_P5gjnV}t&?F#FfEb+xp!BbGBp4S5!}U6J+E=ySDL-cb_y"
    b"bDNnnH4Wn1^DHIl@GHcZ6+KPcTmA-ndq8W}R2=7ESZuQA=vMIn&@by$d#xLgvZQs!6k*e;U%teUWe}utbPl{{_6^icyx_<F4q}Ci"
    b"`RMlxll-vs$;V(^TIJ6hn8J;Tl(Spq+`+WnWvi$GiypgD%Rqarn4hbj;O%$M-6eStQF<;eWu=9zv}1d@rgz!OKk%}B+={PUi=*b~"
    b"c@Ycac2$Sq|E2be2Ri*Xj(+pnXMaIh0zhSWKbsQMvQ8<UZL9!xtO#zn+hM6v2K2;@D)l$5N-2n%K#k)_x-I}P7~!MP{wZfAmtI*q"
    b"Ot5>SJ?R{#<a=@)vzQ9n%3q=Syay<`(kY`uQQ{EK3#Dy(GzFb6X^ly)n1RVlR?9eRgUGwLhKeUFm5Il!GOk)5E%m}Eks2BBWp{^%"
    b";6_J~P-w6>5E%R%*UNK)6w1y1O(DwP$?W3xM;xweYvKEu3GLL?1rF?#UWs>o2{<bI#+iKh?CJu&<Z9bY)dVFH6j`>DF0XuUg;d`4"
    b"R~HhF7xRyS4<#l4$CUaWu={jrn5N9QDP3dv-(*ERhH#ma6@<n_M*cRz`=zN!(q0}S8om=F%@KS}%Q(I$#DpCnVxhZq48dubM%W`3"
    b"{`WHYj(@aYV$vV+clX`2T>K1)+1Y2YHjbhK6C~AUJ+tU8Sm6%_%cWLX3Ec%G74>by2^)|xtb}l?2kP_(5qi6b9pelU9{ljON(XOU"
    b"O)*|#dpLtQj%AoJkNRk0+b!-YPK^ilDh!iE(Kfd|nYI`hwb&V@Z0lRLYI5;HL43ARo9aQQqB&N2t5fix0v-(>D3u(0p8!7(C#!OV"
    b"ofkG6_+|XRUm(j<x8K?d8Zfc?fL(MX6ndsy%}jej6j+LHOUk*Z19u$10$;Kg75>|grjmmit_}hI1VzN&TGUvl=@e!STOeT^?^v!v"
    b"nLQ2l{cPICz%~zBa@;0>6o4FzlK6IP9h{HY$NI5Lxn&wx(%gIfG=C=}kPo-F((<YeZ^jn8>#LPaa&)NAKmKD7a-TqeK66ouHKA&!"
    b"jPX5U!xRVCx*FQw6SZ@i2g`paoA4?#7q$tZ03qDVouidnnAo|aZqtFFc()k6NV9cxXdgw}q)L^$brb<e-&AfN46FpdW^ysg$qB*J"
    b"1w#h1vXM!X6yRgAcMAzu>Cd*h0z}m(=iKYia3&S$*f68_Cf{1Gf;o)7v|#$_J1FHah${6M&5^0pE9IHFLoP;(87kQV=Lz(XTx&=o"
    b"#JtiH6p(?yUio6V)&RPvVywWaxAlH8k?a6D?*=u@lf`KAC#8-V`r}3`!Uez9aN_J;VaXti=n>7$`rxGRo>g=>VfTdXWW_$x+Idnl"
    b"ua1V{Jn+ac)6c3QK(W5gzw{nihe5a*cp~oU{;*JAFT@C9Qdz-h+^MZ|(=j<v+{{O>!L4@TnIsL_JC?#&jY0A41Hr$ZLYuu+B{Kl!"
    b"nRWRLB0imCy0XZ*J{^#3LRNwt5}Y61V7w}j&3Q?%yrSRZ&u7{^hnmI9l#}a=m>lH`jcK^sN*~*Ijw7x<=3gGX%q|n5&DLOAdY3^9"
    b">$;Kwgz%FdMhr~1q;<aJU)wDSp~*8Suf9$8PeE9-zI<QV(l~Q_xRrVH^5OQ_==Q0wSW0>TJ7VocX8BQq%Iw)z1}2Bkbmez0%x|;("
    b"Z8oRvOKLtSsUqfs<-ge>z59j*h)Tou$F@e4+;|vT64*QqEQOZ>4J8=EyNfu_#zu(*i2ASybTE^qjZO4&^5c7YWe21eq|X%m1OG0?"
    b"tvfH=xKM|1qZRR%W4r7|4U&Xy8mGn)=~gzP5?jqV!jbm+OaFXo4|nPmr!6({6W$lT;u?QYZ|aFJ@2CUPxKDE)b_ssQBu11TjwA|6"
    b"8$V6Q&}x3wOa%pN9=Dlh|B6^dW}K*BHwbz(F$s`>=?@}J$A@khOK?@#nQwQIPz{4uEe&tzSoM4Olnc4FHtz7=%u(m}9|G$*)gq4X"
    b"jqI?|21~0o6y&bhuz(c;Lv||+Fxf;9>kea*BE7L!WY$1Hn1+g;b2RIhPwf56X>?umRRz6%6q%v&J3&9YX=zIW?Zj{|fzRherUmdT"
    b"VIiX+nur~m5}i$&2z6tt*~y+U4+v4$jBSxq5pVHD$P_IG_?bVIGru~7dilc_1S5bIrwbT0O1|_gt&O`C?5wIk(F~r8jn<J14otP6"
    b"0r9Vdqg@p1^*q{!;T`Dchj`6n8QcFx4V+BhmmO_cn$e^^-UcLmOmkL^`g%AZ2uFa4$T_Aa-x1S4YM(u|g0y3}JeEi@TRIU)s^JD6"
    b"fdR_c#QA^znC0IgrgHPKo$m6k`@2oeU#4j<@4reNA>+6v#+2dI@&nr?2vdUc=%&O<U3>36(EKP4`Jb(ULLLLWg$Gj=UStUm{PE&U"
    b"a9$(v4c>{N<guhcPLrurVRfUL_nc8m<f(kcp7%dF_H(H=W{MX7E(?zvTN{^Q=L2h^yv4IP;|3<PC`bya{v9q4iS^~M!E8Oy!TET;"
    b"b4e%5rUSi)(a6^`{#PEf8xI3pRVXpFFf>v+X@P&fu;vH$HpRny{cG~=T4eT9leWKoCPfY_yD|~@1LKf6XGfh&-<dg==J+`tX@15`"
    b"+j+*6Z<U_e4RkeW*Z5KJIkwKfg+!{nGbTVW{10mQU1CWBCEksIf%B;f!c-;Yx-`R#cBla`t2TX=U$2G-U{2I-Jkg~|r(*959Qb)M"
    b"1Gey;OOEU7jqE=g4R=zjHqY&ksJz`1xDx<Egw_Ox&U5w6OgI9{LONbODa1AkLgH_7Y2B&@FJ;!C(MMIoXCboUy^TE0${*gx11hq{"
    b"r|yQbAy1MAS{Qkm6Jy=Xpv>${5L$ab)ZmyW2jU!WLasp)rbl}m<6sh;=MnZeUBGbM>hY_V1e!fx3pB7ae|Qh7y)w4vfn6gkOntv&"
    b"|CEu@*^BeohZai}y}iGkm8nt>_HkSnbdDWX&2*=Z?p|n}MfTA#u^&7)wvrHXy502>K@OcepwO6oY<wJeKx^DDq7byZdoCzg+9Ru6"
    b"2}VG&bH*VZtdQ$v=EeTTOu!0HaiTo%v>N-q#p?H1PA17Iv}qdMXox0u5^&e0;P#l;ALe{^$rC#9%EhoQHPP$8#+ReB0)c3JbQo)g"
    b"yQNQT8`R(PvD_Fw1C60VKjS!n)Ge($APO^HQ}!1B9ln{IWg9p2lZvtC8M3h4;K?105^m|`(sLgYd&hud@)QPpf(2NcgGct%8h{wB"
    b"G>2;UfdAzs{&yv4snhSC_tah6#uM(NW1TjQ?QYpn@T<4Er{WVXaft?p*3=sh72uRY`+TwgFNIZtosG|VqzDa>H(B^c-OojuFnJw&"
    b"0L0}wC;-AxDt}j-A&msi#M&$aA7oaTw|sPUprZL>bq!ysV9mq3Z5$cLT6?@^0v^hyI0r6#f~zuNL&nmbo?RI!)E)V_zDfrhEFzWf"
    b"QY*yo>N!Ea*|Tv!GAzW=Z@u~`a8U;2EP+COoqN3M>SR9h^RL2H1@{$>BGGjOGfIs8KFtE>XWX0)uPtp2AyP%0`VEgo)0o!AyEYyg"
    b"T;7Un^T(~qab)TA`~jQK|D^|cG_PdE{8o<dbhY`F`xycwUc6BT*Z?l3rq333dld3#8-|lP9ovx*fdqv4%wKXT?pUq0p@OHPwKx~g"
    b"Z5R}quP*Zg)l8J627U}ss=xX2$3#^7(_kdCABp|B)P2i*mqcxCMwGaS;KT>sh_VjK$8?-sGZv40u{!~nkhPokwrVo@cg5(cZ|8a-"
    b"pzD-ZnEZT{Y;8jxuAY8`YNJ}+U^ASX4znqYNlQah)y<qQE;ue)O6LHo6|^Pd$vu|TpvM6jkf`bm7Gv6qj&N{)9c6W%d^}bGs3U+$"
    b"a#tUT3l4|5XEVHI`8Hm&<Y{tu<1h{ha~?09LtmeVU0J1p=$zF8-+dwvL|+dkAV45*9*8a_YP?P=Qt4})o*6HWyInFo`f<PeIwRYR"
    b"&$7lqzOQbq_UT<N^QYG4?aobc+d)%3ajSQnW)Q7qD*lF!96EP!KjI!>?tKdaZ<DAZ9hD_%mlf1+pG^tcUt#`h7Typ>WW+1-KQ1Jv"
    b"_bHNL^o93GP`#lE8Mw;P0v|pH?7&>CkruE+iV5qSudNjav1F7O8@#Z_ZQ-ij5uOE7w};57>J5vMjp^JaLD1d2Z@W_}8tN`i9kAmf"
    b"u&;L~%dT72<j-$GT~B)M+$pz6^Y<uk0jBoA-Tn2k6?u@07c+Ty+I;@htFPYb_KDOB2kp_p`dmVZA`2uVIWulsS)ef8<%aHa*<XOa"
    b"igz2`Xn|bYN#0Wajw2q|m3MIaV>+%Rhj~r5>N2I;rCNtovy)$e8IWOeD6%x8`F%)}<68sO;~DN(z-?`6vQbHSRkqkWuGhV+pa_$$"
    b"D!w!gt+SB6`ZdmnIR3Qo-Wa0YVnFv!GY!IVrs^Leu#*qO|Kb#JAB;#Cy$2ou@6=$ZLG)({;OpgmS44GQorDrihau_ZFq#OCf`4%7"
    b"6w$u4Lh5=8N@5@T`-MlqU2q6YG61R=uBzV>2dsI_30`{#cz+!uJ)F=@0+J};h<5G^`@MbZ3Wky$7CUDfXOtMwY!h?&wuc>Li#(3P"
    b"I+HGO&g<3(s&yeC;dCz|qxCGlT(X0(Fm<{UfHhxH%RQQNeu^fe)?$dfdvkf%RYB)^{O+o-{oReY)K(!@=2$@W+?D&854=XC2z}E}"
    b"`leu#xn;R@as1cZKjc!lGmuc<{X7;H0&S5b7N|{1VBc6@+f~2&>0Lq#8>QNQw%0_n4_RQkVt47lW$;}iBM}y|VA?H01`gFZJhWZl"
    b"t0UmhCE}`($J?^Cb1kPgfhW~2<A=4gPUS|_+Ga1+W>}1CCJM}LSH+TgLOfp6m=4FNs7DkpW+xdRnVb7E`8RXzg(otO#Fi1J_X{sU"
    b"3m;c=zdU*q2gNM@TQWeP@61hXQ(g|0s@r*v6|<L}NZSi0p(ku)<a*{f4_~`Pz)VDHpn>*EDA3Le2|K-bDNpjPkJy_j1K-bjTVlpX"
    b"6z%N<mOAlH6ugOm;qNqmbV$#<y%w^RL=*lmrb>SAaWwfa(p80A^l`uf8l8>wjq{LSik}5yC-$)JE*hS}d}OKH_SJd|ZNVMzOX@-="
    b"GBsdz5%X&xh^8itcT)XWIFwPgam8DHmQKu9yVSYCfm1G18Zz(L_dbl7^G`!Ujf~kXL)M<KtGjZQaL{O?a1$`0lNv0#Sy!((3#zHo"
    b"Rl^+*r_2+Zvq9iWyDB(?KBa8D>6`m97(O&7(!NhAi7zw`sLs_XA%tXHO)e+BOBPhvrUNM-?~zupE>m_8gF%pf=Y|ogyr#s2oYa9;"
    b"Fx<S^g2TD6XzOJvtn9FE0YZ^dX|#-#+Q;l4e;iHBlXr-Vir<?3oCWwC9E$L<a<bk0fiAD!Ns`)BY0SvPXLaav8lQBicOz*)9c2-i"
    b"p%eqTggBd!cohuRfEN9JnD)M}!oUe~E2P?uFU_qo89wo;oq3MqugL+VlD+eIw=`XnzO}@k2EF*e)!<lWtKhm6_;p4cmDz0VYK5%Q"
    b"(b2Rc-T7U`BkAC1sx-}}-EgJ|NRjihfacC<boHH|OflD74RGT)Cr2#sez1$3zPt=(|12C4&^1p_=iV82IQxubxZQ^@kp$^UO$^wg"
    b"p!*~WyRP48s}jmPgT$i+AxEcUBD~2+S}`N~x>9Pn|HMJ^v5Z_W7q#L8Kbis!3;ZcsT%N7-^j0@%LgMj|gJm|!Pz4c>93|@`P4I7g"
    b"RpAV__@;_dK9tkbi&Ltet;FLnO<EQUxY9~~L?2fszazBd4V)>)O~dv8%K*k6|IW&yikb{UF=o_?mU0@Fs!UgW%MS?de|n~q3ka?7"
    b"D6x@4{I)Uapz&PUsO-ODT)Ix=b#G>4-YdH<ru2@8(LiCg(-I1V)7{0<_KYV?+#h(Wy!w|;t&nida%6%7^@Lo>`b}9Hd2%<l6($pD"
    b"iwXg+VfT+7-tQb56bt<z!+3`NaUjmWX~vtt&JZWd1ss9@8a-kh)1v9&V^GAj7@^i!bv%1oF}6Mw_*UP7!L;BPTj2bzZQ1$VLxMa%"
    b"083i23_E{~UC+mij}qS;YNFWXT-5b$>;(Gu?%P2sX~X$oxT?=T$$ocX5?MvYNhG6?v+r~!!j`1D=u#?nF>sQDA)N}$_2Uab8#|3;"
    b"NL11X#E=|$S<!X_eezG=m=YukyhO|o4J?B*eMS7gJ%}`5y1w#c0=V^GkK}L6(4LExw`~sqTs|%ci8%T=CQfv(N<Q*2y^mE5VmO#p"
    b"Zl8=yVtd?!!hw6BBe+($@@{)&V9C04B2<#eafZ2sv*{O@-8l0_<7wkTUMdr)zD%+njMnaEJ_pKD5&+8au9#QRL|6t(ja?F}86qi|"
    b"PizS!xXo9WU~%Eu&HZ{oq_iFdCmWE0g~_3kRv(bMDK>owss53BBnHsZt8Y3u_<40LkZ9_0<OXdQyTUXkV77G2n=r5gpwT(@Z2^_1"
    b"`5cSf9~3z<+yL}E{gbpHo$f418!_*8TgN0Zl>|UZg*19{46RI?#wnVCS7`}1H5Ha~`w(LnE^}AUMP!R{ZzWm{llp*WupHdu$J}r%"
    b"CDef;>Ljmt<oYdoL!$GwT*-~-OiaHYC%X#{HJr$PzcW`HFn4f35_@pZ<m<WVW>@N5N*Y(S0+>PlrWdGx;7><(A2eYWM1#Irk4e~v"
    b"TK@~lziZah#epEcLOH)_{c_sS`gg)``=`-g^Y`DyoG9y@W~AKZSg@HwqHZuo*5}wG(jo_g2k9DWbo^=1I)7P-ljl40wUGdh)3uWd"
    b"UoNRhxqQnBwe%EHr;&H^_=^bfnAtQ%|2l3F&|THxqvPe>O{cDVJl7_y7ZR@NQWM^gl_@giaNN7NRyBuQ3M7ePX)<PkVwt6p1X&{~"
    b"K_cdxf}lVpW!kN4b3{oDSkQ2gSmFauJp1Ix2~P!L%LUgIZbW2Yui4z(I>O*>WUvyRBes;5hS!dD2&zX>;c{8x5ZXyR&2Vxf^|s5P"
    b"Cf+O0{ublc<lh!!6GO=#P_X?mE(YcrXHbkYKAojzyY?YcHjDzp1j>0RMSX<`$VJ)8snSc4^ISI6p95=RX;0o*G?k)>8)ZtJ*G?LA"
    b"X#Z*=QijV}g@^N*)*OK0>MQWbP+7IsEzU1(3J-9R6oTB4up)OMA`ZvGiHL5t7HKNEHkg6cz*J<{7hdJ>7sbW1s?n=gFK32);&w_J"
    b"v?_&jvOnCkN{E+)qFJuy=bI*ude$twc^bJ7@{Sw#w-^VqJzHAUHANwO?&@7*B+~hmABwXto4vBtBS!W}K>(#4NaY`rwy{3_AeQEK"
    b"LWl~L=iD-*?2^|F^l1{-e|dG^#R-Mx=qJzK&%vf@v-(BB=~Ul&bY#88jJ%sB%tIDVY3W{R*lqtm+taD&U@MEsBZ5yOc>*|F4(IYQ"
    b"t%|D9p@g#wz(eCs5Y?32Al+qH?tQ)X7MqI<F~oYJbl(f}P8h(JA)yd7$F3Oq7A8Cx1W3@GLjXdXK&3>;s&mdC8>lbGpE!G-fV^kW"
    b"IIIi%=3$b7=wIt(?!?`;sOqBmAqngOE5%<%@wX)2E|O`In=>sw4c5KWxnNTI78}4q_1SS%0V)i<ZADK2<C5Y;YDV&=K*7Y$YE?|Y"
    b"+`&p@QMd@wBxzolX(p|DJ+rpI(*=By$RDW;J2y-0+cB-lS|?qi&Fn|=8AO0y5dVp+zB|{ScUp!s&^L+K#K4QWbt(87&-eCG0iAQD"
    b"ty=>rlDf8IAeapFlh(;wi6j>{$n?P$eG3|YebgcqU)VWRaUDs~meLVL#01-0WqbQhNcT&vBD!~(dx_0b%mx@IX^BW$Yr7GwPK^BH"
    b"nXoI{(_#K%Ev+viGq$X`h<-N?_PF-P1Uhmbv^rSQv>%YP&Fachvw^syiG(fL)4z;qQO|u2Cc}yRts?OUu{L2b8=NMQZ?K24%woS<"
    b"6NPU!`~$zJxhVG^&pZ307tD9(+dQDD7t3>9N8aMbi4mmcX(pX}5XT1q)`1-3N7x!%9e}Wg&D2GgRnwQEjQBo!*|cG;&0sE4N<@%M"
    b"SuLyCNWaQJB_W+2?l?=|2&>B<U{Z(`9BKJzyBcaJN*D6bctFXVD6&**56nq7(`Dq@S}6r~{Gbu{`Q2B5$BK}$K8|rx8M8|)A+E#;"
    b"*8D^PA5y#Y5yM}U8N62ASa<gbJ_*&=rn0CJ&dkJh!9aJ$aQ>aCR@}BU)1X|6%V&gMY7kSUnBd*#j?RjB1}Ur&CwqD7mv+z4Xv8jX"
    b"_)&Z;u&jeiX+XF<6$?48X)L@~3P)!1)Hq3Y!ojg8g-WTjN{&n0U}VoHnuOJ?n0mtu($@LQhrXUI>-l9-TyMv{oatPHDK|ypZ+are"
    b"U>tzRv-O%m$r>Z91S^NBtls&#LXB+MHo40xd;$%W=tSdZ7ntO{9eD^C4QYrwPDW%IGWt28QaAgv%6ypcI>sq88fe}9nJ4T5Z#@@("
    b"@~b9&|3k~`N2)=~zY?|=OTb-vhQJ(MWFy?SV3X&cym-!fM?q}H&q^~$a*$?)TI?1ZF!`B~-rIt9_wTtdUy41}4zC9$2|pWwWC0H8"
    b"ncv6_f$ma`H9SC|{Vq)pb*UoUic`>{96NCYEf-43a$iV)ZfW1ZG8Z7yXg%vQqqc(8q?LCKo;k@i(uBdFHQkGJ0TAG-x-~xkmwYT7"
    b"o8HSW_J-W0#{Kt10)B%W$^Xy=&Ix&`ynT96^W>R7vI3=DML#z=D2`9=7=kO#(_x<VLMTdI0GXzkB@qK7+qlsf65AL(yTqZ|r`Ci*"
    b"pQ7$%pqy`qY9Y`EsEIV79s~%E*%+>sNzlFA<@^D(mW)Kka0+?i;(*oce@=y{Jd@*E9PH7e-aEdByssVM@n#%L5S6cJk2vomljhlW"
    b"<Da?A$zWQ9_eEGz&xwFS-bbB5D}zhCTJ0#a8~h?fPXbded*dBgn9%hyX`5<g%akKeVqez1Hk8iKlxui#%v)@t>H%xo$~W3&Nnav-"
    b"12`gvRmBRL;G)*NYq%%e!S-qByP+!uZkrc6C^27H<Z{|rfPTKFkAPd!s>FX1VFYDcYy^vtK}!21lG4M7zzby{v{P|9%zwS`MItzc"
    b"5g83~qtJ2PbKH|1PQw1gk7J4A{0cY->c{YO)2WZP|1AqE+%DsNc%)Q|*4DYGyuR}w2rI~Oylb%E@_1*uy?h>tyI5Cs{skbRSc`B^"
    b"e?K#hTt-?;;6(lg=`Z<gF<p<*kQI;2i$%3d{%66d6b%+|;G?)24@PDIkxI}rCN{RMh6nX<V*~*|@9?sp!cB*XadrSRPDgpyZzFqF"
    b"yCCSHH<`%}M|D5*F}Xdug?L*=Fs+U_;2p>mKvLVCiij`uEqz*Ut3Lb*zT7bZZ0tit3rxwkIEapLh1%#H>Io!F>h}nGFaft+EH$8c"
    b"u>FJB4Z@SJx-NLbV{KuYSHnJ??f5g#>wI5YZoh1Hp?Cd5!$VOx>&!FR!RZK3|0vt#jCw0lG@`4gR>7;W)v_cTCsU|<^NoY-th)}-"
    b"jTZY&{GtPLu~RmFJb3|ckPCer9d73z>AKuc)r0y>R=NWd8F4(gq{Ha2GKYG#z+oNS{&-u3>VuntXcuh6$DZIAVFqA5*B8aG%>tdj"
    b"!R*3fI~D{*F-R_Tp$j3;(+hKMNX8>y3qcQ2ESF3OZ#;6iV?p9{JQPC-9*)le213w$<Q_~E@(|70BuEp#WRyExZ-t=<T|X)&n!-H-"
    b"_*hENY8SYtgy!mY_U<!g<<`L6pZ-qcvhAe&d=LI!YKM!I=CO2&@*qpycooK|F61!|Z-3p^SK;1Ht)}L+mg<H-Fw}5WCvldi#pQSw"
    b"7m%~z2#w0DjKF&}e15LXBd!x&uVA+;NF2fZ1{XIe*Mjw_X><35Jwi21hD#j7(#)Zq&V_r|y=uj?&Z!S{qrXT7m~})ie7k!VS0qym"
    b"lr6c})?2T(OgJw-i`60{s$gAn2?{opyzIqqonSK+WM5)8Q~x#5Q&Mnw-pKB7;Lc+3q7@<L{+dYzwZU@kT*-G*`3w;I#{JDa{D7@N"
    b"62+gh-?eXth=RdOZn8}3`ovzhL9lTXBr8r}GIxuKYF3UQI8FC!frLKcMV$yXxM>_(`}C7zp(Zba@nXo0kX9Y{v#ZIB7--fFO|a_a"
    b"8>cW_w{ovX1kV1zH?siy=7}poH8eh1=CQ*FD@!}>0{!FzW<BIU2+MbHI;UdGqGd_a)cYqNm0`9KYMq+jz#cJNafXh&HQ~y;f9aW="
    b"m?h$U&-2MUh+6#jlz7uIWnL{i!)uM3phe5qN#&(n>dtxDo^A)niTqHGY=kQS00000Lg;35DVvLx00GUC286(X0RR91Bl!Js6c;-%"
    b"0{{R300dcD"
)


def gamma_dec(k):
    """Higham Theorem 3.5 constant gamma_k = k*u / (1 - k*u) in 50-digit ROUND_CEILING Decimal."""
    getcontext().rounding = ROUND_CEILING
    ku = Decimal(k) * DEC_U
    if ku >= DEC_1:
        raise RuntimeError("Dimension too large for IEEE-754 gamma bound")
    return ku / (DEC_1 - ku)


def dec_ceil(val):
    getcontext().rounding = ROUND_CEILING
    return Decimal.from_float(float(val))


def dec_fnorm_exact(arr):
    """Exact 50-digit ROUND_CEILING Frobenius norm upper bound from float64 array entries."""
    getcontext().rounding = ROUND_CEILING
    acc = DEC_0
    for v in np.asarray(arr, dtype=np.float64).ravel():
        dv = Decimal.from_float(float(v))
        acc += dv * dv
    return acc.sqrt() if acc > DEC_0 else DEC_0


def dec_fnorm_fast(arr):
    """Higham-certified fast Frobenius norm upper bound using C norm + exact size gamma."""
    getcontext().rounding = ROUND_CEILING
    n_elems = int(arr.size)
    raw = Decimal.from_float(float(np.linalg.norm(arr)))
    g = gamma_dec(n_elems + 1)
    return (raw / ((DEC_1 - g) * (DEC_1 - DEC_U))) + Decimal(n_elems) * DEC_ETA


def verify_lower_bound():
    """Exact 8x8 integer matrix check: (4 H_tri + 3 I_8)^2 = 6 (4 H_tri + 3 I_8) => e_0 >= -3/4."""
    # Swap gates on 3 qubits (i < j): bitmask 4*b0 + 2*b1 + b2
    p = [[0] * 8 for _ in range(8)]
    for (i, j) in ((0, 1), (1, 2), (0, 2)):
        si, sj = 2 - i, 2 - j
        for st in range(8):
            bi = (st >> si) & 1
            bj = (st >> sj) & 1
            sw = st ^ ((bi ^ bj) << si) ^ ((bi ^ bj) << sj)
            p[st][sw] += 2
            p[st][st] -= 1
    for i in range(8):
        p[i][i] += 3
    for i in range(8):
        for j in range(8):
            if p[i][j] != p[j][i]:
                raise RuntimeError("Exact lower-bound projector symmetry check failed")
            dot = sum(p[i][k] * p[k][j] for k in range(8))
            if dot != 6 * p[i][j]:
                raise RuntimeError("Exact lower-bound projector idempotency check failed")
    return "-3/4"


def solve_rational_linear(A_mat, B_mat):
    """Exact rational Gaussian elimination solving A X = B over Fraction."""
    n = len(A_mat)
    m = len(B_mat[0])
    aug = [[Fraction(A_mat[r][c]) for c in range(n)] + [Fraction(B_mat[r][c]) for c in range(m)] for r in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv < 0:
            raise RuntimeError("Singular linear system in exact Cayley solver")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1, 1) / aug[col][col]
        aug[col] = [v * inv_p for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(n + m)]
    return [row[n:] for row in aug]


def verify_exact_gates(p18_num=P18_NUM, p18_den=P18_DEN):
    """Build exact SO(4) Cayley gates from rationals, verify U^T U = I and det = 1, bound float error."""
    if len(p18_num) != 18 or p18_den <= 0:
        raise RuntimeError("Invalid gate parameter length or denominator")
    getcontext().rounding = ROUND_CEILING
    u_floats = []
    u_deltas = []
    u_fnorms = []
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    for k in range(3):
        pk = [Fraction(int(p18_num[6 * k + idx]), int(p18_den)) for idx in range(6)]
        S = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for idx, (r, c) in enumerate(pairs):
            S[r][c] = pk[idx]
            S[c][r] = -pk[idx]
        A = [[Fraction(1 if i == j else 0) + S[i][j] for j in range(4)] for i in range(4)]
        B = [[Fraction(1 if i == j else 0) - S[i][j] for j in range(4)] for i in range(4)]
        U_rat = solve_rational_linear(A, B)
        # Verify exact U^T U == I_4
        for i in range(4):
            for j in range(4):
                dot = sum(U_rat[r][i] * U_rat[r][j] for r in range(4))
                if dot != Fraction(1 if i == j else 0):
                    raise RuntimeError(f"Gate {k} failed exact orthogonality check")
        # Verify exact 4x4 determinant == +1 via Laplace expansion
        def det_frac(mat):
            sz = len(mat)
            if sz == 1:
                return mat[0][0]
            if sz == 2:
                return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
            tot = Fraction(0)
            for c in range(sz):
                sub = [[mat[r][cc] for cc in range(sz) if cc != c] for r in range(1, sz)]
                tot += (Fraction(1 if c % 2 == 0 else -1)) * mat[0][c] * det_frac(sub)
            return tot
        if det_frac(U_rat) != Fraction(1):
            raise RuntimeError(f"Gate {k} determinant is not +1")

        uf = np.array([[float(U_rat[i][j]) for j in range(4)] for i in range(4)], dtype=np.float64)
        err_sq = DEC_0
        for i in range(4):
            for j in range(4):
                exact_dec = Decimal(U_rat[i][j].numerator) / Decimal(U_rat[i][j].denominator)
                # Bound division error in exact decimal by 2 ulps of 50 digits
                div_ulp = abs(exact_dec) * Decimal("1e-48")
                diff = abs(Decimal.from_float(float(uf[i, j])) - exact_dec) + div_ulp
                err_sq += diff * diff
        du = err_sq.sqrt() if err_sq > DEC_0 else DEC_0
        if du > Decimal("1e-13"):
            raise RuntimeError(f"Gate float64 quantization error unexpectedly large: {du}")
        u_floats.append(uf)
        u_deltas.append(du)
        u_fnorms.append(dec_fnorm_exact(uf))
    return u_floats[0], u_floats[1], u_floats[2], u_deltas, u_fnorms


def make_twisted_ops():
    """Exact float64 h_+, h_- and 50-digit ROUND_CEILING ||h_hat - h_exact||_F bound."""
    getcontext().rounding = ROUND_CEILING
    sx = np.array([[0.0, 0.5], [0.5, 0.0]], dtype=np.float64)
    sz = np.array([[0.5, 0.0], [0.0, -0.5]], dtype=np.float64)
    isy = np.array([[0.0, 0.5], [-0.5, 0.0]], dtype=np.float64)
    base = -0.5 * (np.kron(sx, sx) + np.kron(sz, sz)) - np.kron(isy, isy)
    twist = np.kron(sx, sz) - np.kron(sz, sx)
    s3_f = math.sqrt(3.0) / 2.0
    hp_f = base + s3_f * twist
    hm_f = base - s3_f * twist

    # Exact rational base * 8 and twist * 8 integer matrices
    sx2 = [[0, 1], [1, 0]]
    sz2 = [[1, 0], [0, -1]]
    isy2 = [[0, 1], [-1, 0]]
    def kron2(a, b):
        return [[a[i // 2][j // 2] * b[i % 2][j % 2] for j in range(4)] for i in range(4)]
    kxx = kron2(sx2, sx2)
    kzz = kron2(sz2, sz2)
    kyy = kron2(isy2, isy2)
    kxz = kron2(sx2, sz2)
    kzx = kron2(sz2, sx2)
    s3_exact = DEC_3.sqrt()
    s3_ulp = s3_exact * Decimal("1e-48")
    err_p_sq, err_m_sq = DEC_0, DEC_0
    for i in range(4):
        for j in range(4):
            rat = Decimal(-kxx[i][j] - kzz[i][j] - 2 * kyy[i][j]) / Decimal(8)
            tw = Decimal(kxz[i][j] - kzx[i][j]) / Decimal(8)
            exact_p = rat + tw * s3_exact
            exact_m = rat - tw * s3_exact
            uncert = abs(tw) * s3_ulp
            dp = abs(Decimal.from_float(float(hp_f[i, j])) - exact_p) + uncert
            dm = abs(Decimal.from_float(float(hm_f[i, j])) - exact_m) + uncert
            err_p_sq += dp * dp
            err_m_sq += dm * dm
    return hp_f, hm_f, err_p_sq.sqrt(), err_m_sq.sqrt(), dec_fnorm_exact(hp_f), dec_fnorm_exact(hm_f)


def build_dressed_op(h_f, delta_h, h_fnorm, bond_pair_local, gate_layers, u_floats, u_deltas, u_fnorms, nq):
    """Conjugate 2-qubit operator through L3->L2->L1 gates on nq qubits with certified Decimal Frobenius error."""
    getcontext().rounding = ROUND_CEILING
    dim = 1 << nq
    qa0, qb0 = bond_pair_local
    # Embed h_f onto (qa0, qb0) in nq qubits
    M = np.zeros((dim, dim), dtype=np.float64)
    # Build via Kronecker identity embedding
    M_t = np.eye(dim, dtype=np.float64).reshape((2,) * nq + (dim,))
    M_t = np.tensordot(h_f.reshape(2, 2, 2, 2), M_t, axes=([2, 3], [qa0, qb0]))
    rest = [q for q in range(nq) if q not in (qa0, qb0)]
    perm = [0] * (nq + 1)
    perm[qa0] = 0
    perm[qb0] = 1
    for i, q in enumerate(rest):
        perm[q] = 2 + i
    perm[nq] = nq
    M = np.transpose(M_t, perm).reshape(dim, dim)
    scale_id = DEC_2 ** ((nq - 2) / DEC_2) if (nq - 2) % 2 == 0 else (DEC_2 ** ((nq - 3) // 2)) * DEC_SQRT2_CEIL
    eps_M = delta_h * scale_id
    m_fnorm = h_fnorm * scale_id
    gam4 = gamma_dec(4)
    eta_sub = Decimal(4 * dim) * DEC_ETA

    for layer_idx, gate_pairs in gate_layers:
        u_f = u_floats[layer_idx]
        du = u_deltas[layer_idx]
        un = u_fnorms[layer_idx]
        for (p, q) in gate_pairs:
            # Left multiply: M_perm = u_f.T @ M (acting on bra axes p, q)
            rest_q = [x for x in range(nq) if x != p and x != q]
            bra_axes = [p, q] + rest_q
            inv_bra = [0] * nq
            for idx, ax in enumerate(bra_axes):
                inv_bra[ax] = idx
            M_bra = np.transpose(M.reshape((2,) * (2 * nq)), bra_axes + list(range(nq, 2 * nq))).reshape(4, -1)
            T1_bra = (u_f.T @ M_bra).reshape((2,) * (2 * nq))
            T1 = np.transpose(T1_bra, inv_bra + list(range(nq, 2 * nq))).reshape(dim, dim)
            t1_fnorm = dec_fnorm_fast(T1)
            round_L = gam4 * un * m_fnorm + eta_sub

            # Right multiply: M_new = T1 @ u_f (acting on ket axes nq+p, nq+q)
            ket_axes = [nq + x for x in rest_q] + [nq + p, nq + q]
            inv_ket = [0] * nq
            for idx, ax in enumerate(rest_q):
                inv_ket[ax] = idx
            inv_ket[p] = nq - 2
            inv_ket[q] = nq - 1
            T1_ket = np.transpose(T1.reshape((2,) * (2 * nq)), list(range(nq)) + ket_axes).reshape(-1, 4)
            M_ket = (T1_ket @ u_f).reshape((2,) * (2 * nq))
            M = np.transpose(M_ket, list(range(nq)) + [nq + ix for ix in inv_ket]).reshape(dim, dim)

            round_R = gam4 * t1_fnorm * un + eta_sub
            eps_M = eps_M + du * (DEC_2 + du) * m_fnorm + round_L * (DEC_1 + du) + round_R
            m_fnorm = dec_fnorm_fast(M)
    M = 0.5 * (M + M.T)
    eps_M = eps_M * (DEC_1 + DEC_U) + m_fnorm * DEC_U + eta_sub
    return M, eps_M


def periodic_qr_left(cols, n_pass=8):
    """Canonicalize W-site column MPS via periodic QR with non-negative R diagonals."""
    W = len(cols)
    c = [a.copy() for a in cols]
    for _ in range(n_pass):
        for r in range(W):
            dL, _, dR = c[r].shape
            Q, R = np.linalg.qr(c[r].reshape(dL * 2, dR))
            s = np.where(np.diag(R) >= 0, 1.0, -1.0)
            Q = Q * s[None, :]
            R = s[:, None] * R
            R /= (np.linalg.norm(R) / math.sqrt(dR))
            c[r] = Q.reshape(dL, 2, dR)
            rn = (r + 1) % W
            c[rn] = np.einsum("ij,jsr->isr", R, c[rn])
    return c


def build_inf_mpo_tri(W, h_fx=-0.42, j_edge=0.92):
    sx = np.array([[0.0, 0.5], [0.5, 0.0]])
    sz = np.array([[0.5, 0.0], [0.0, -0.5]])
    isy = np.array([[0.0, 0.5], [-0.5, 0.0]])
    I2 = np.eye(2)
    s3 = math.sqrt(3.0) / 2.0
    ops_src = [sx, sz, isy]
    ops_dst_p = [-0.5 * sx + s3 * sz, -0.5 * sz - s3 * sx, -1.0 * isy]
    ops_dst_m = [-0.5 * sx - s3 * sz, -0.5 * sz + s3 * sx, -1.0 * isy]
    dw = 2 + 3 * W
    trans = []
    for r in range(W):
        t = [(0, 0, I2), (1, 1, I2)]
        if r == 0 or r == W - 1:
            t.append((0, 1, h_fx * sx))
        for a in range(3):
            t.append((0, 2 + a, ops_src[a]))
        for d in range(1, W):
            for a in range(3):
                t.append((2 + 3 * (d - 1) + a, 2 + 3 * d + a, I2))
        if r > 0:
            for a in range(3):
                t.append((2 + a, 1, ops_dst_m[a]))
        if r < W - 1:
            for a in range(3):
                t.append((2 + 3 * (W - 2) + a, 1, ops_dst_m[a]))
        sc = j_edge if (r == 0 or r == W - 1) else 1.0
        for a in range(3):
            t.append((2 + 3 * (W - 1) + a, 1, sc * ops_dst_p[a]))
        trans.append(t)
    by_wl, by_wr, one_site = [], [], []
    for r in range(W):
        d1, d2, id_p, gen = {}, {}, [], {}
        for wl, wr, op in trans[r]:
            d1.setdefault(wl, []).append((wr, op))
            d2.setdefault(wr, []).append((wl, op))
            if op is I2:
                id_p.append((wl, wr))
            else:
                gen.setdefault(wl, []).append((wr, op))
        by_wl.append(d1)
        by_wr.append(d2)
        one_site.append((id_p, list(gen.items())))
    return dw, I2, by_wl, by_wr, one_site


def solve_lanczos_min(matvec, x0, n_lan=14):
    q = x0.ravel().copy()
    nrm0 = np.linalg.norm(q)
    if nrm0 < 1e-15:
        return x0
    q /= nrm0
    Q = [q]
    alphas, betas = [], []
    w = matvec(q)
    a = float(np.dot(q, w))
    w -= a * q
    alphas.append(a)
    for _ in range(1, n_lan):
        b = float(np.linalg.norm(w))
        if b < 1e-12:
            break
        betas.append(b)
        q = w / b
        for prev in Q:
            q -= float(np.dot(prev, q)) * prev
        nrm = float(np.linalg.norm(q))
        if nrm < 1e-12:
            break
        q /= nrm
        Q.append(q)
        w = matvec(q) - b * Q[-2]
        a = float(np.dot(q, w))
        w -= a * q
        alphas.append(a)
    T = np.diag(alphas) + np.diag(betas, 1) + np.diag(betas, -1)
    _, evecs = np.linalg.eigh(T)
    v_opt = sum(evecs[j, 0] * Q[j] for j in range(len(Q)))
    v_opt /= np.linalg.norm(v_opt)
    return v_opt.reshape(x0.shape)


def decode_and_refine_mps():
    raw = lzma.decompress(base64.b85decode(B85_SEED))
    n_meta = (W_STRIP * CHI_BOND + 1) * 4
    raw_q = raw[:-n_meta]
    meta = np.frombuffer(raw[-n_meta:], dtype=np.float32)
    ws = meta[:-1].reshape(W_STRIP, CHI_BOND).astype(np.float64)
    S = float(meta[-1])
    n_elems = W_STRIP * CHI_BOND * 2 * CHI_BOND
    if len(raw_q) == n_elems:
        qi = np.frombuffer(raw_q, dtype=np.int8).reshape(W_STRIP, CHI_BOND, 2, CHI_BOND).astype(np.float64)
    else:
        b_hi = np.frombuffer(raw_q[:n_elems], dtype=np.uint8).astype(np.uint16)
        b_lo = np.frombuffer(raw_q[n_elems:], dtype=np.uint8).astype(np.uint16)
        qi = ((b_hi << 8) | b_lo).astype(np.int16).reshape(W_STRIP, CHI_BOND, 2, CHI_BOND).astype(np.float64)
    cols = []
    for r in range(W_STRIP):
        rn = (r + 1) % W_STRIP
        cols.append(qi[r] / (S * ws[r][:, None, None] * ws[rn][None, None, :]))
    AL = periodic_qr_left(cols, n_pass=6)

    W, chi = W_STRIP, CHI_BOND
    dw, I2, by_wl, by_wr, one_site = build_inf_mpo_tri(W, h_fx=H_FX, j_edge=J_EDGE)

    def upd_L(Ln, Ak, by_wl_r):
        dR = Ak.shape[2]
        A0, A1 = Ak[:, 0, :], Ak[:, 1, :]
        out = np.zeros((dw, dR, dR))
        for wl, lst in by_wl_r.items():
            Lm = Ln[wl]
            if not np.any(Lm):
                continue
            LA0, LA1 = Lm @ A0, Lm @ A1
            if len(lst) == 1 and lst[0][1] is I2:
                out[lst[0][0]] += A0.T @ LA0 + A1.T @ LA1
            else:
                B00, B01, B10, B11 = A0.T @ LA0, A0.T @ LA1, A1.T @ LA0, A1.T @ LA1
                for wr, op in lst:
                    if op[0, 0]: out[wr] += op[0, 0] * B00
                    if op[0, 1]: out[wr] += op[0, 1] * B01
                    if op[1, 0]: out[wr] += op[1, 0] * B10
                    if op[1, 1]: out[wr] += op[1, 1] * B11
        return out

    def upd_R(Rn, Ak, by_wr_r):
        dL = Ak.shape[0]
        A0, A1 = Ak[:, 0, :], Ak[:, 1, :]
        out = np.zeros((dw, dL, dL))
        for wr, lst in by_wr_r.items():
            Rm = Rn[wr]
            if not np.any(Rm):
                continue
            AR0, AR1 = A0 @ Rm, A1 @ Rm
            if len(lst) == 1 and lst[0][1] is I2:
                out[lst[0][0]] += AR0 @ A0.T + AR1 @ A1.T
            else:
                B00, B01, B10, B11 = AR0 @ A0.T, AR0 @ A1.T, AR1 @ A0.T, AR1 @ A1.T
                for wl, op in lst:
                    if op[0, 0]: out[wl] += op[0, 0] * B00
                    if op[0, 1]: out[wl] += op[0, 1] * B01
                    if op[1, 0]: out[wl] += op[1, 0] * B10
                    if op[1, 1]: out[wl] += op[1, 1] * B11
        return out

    R_fp = np.eye(chi) / chi
    for _ in range(40):
        X = R_fp
        for r in range(W - 1, -1, -1):
            Ar = AL[r]
            X = Ar[:, 0, :] @ X @ Ar[:, 0, :].T + Ar[:, 1, :] @ X @ Ar[:, 1, :].T
        X = 0.5 * (X + X.T)
        R_fp = X / np.trace(X)
    ev, evec = np.linalg.eigh(R_fp)
    C0 = evec @ np.diag(np.sqrt(np.maximum(ev, 1e-10))) @ evec.T
    AR = [a.copy() for a in AL]
    AR[W - 1] = np.einsum("lsr,rk->lsk", AR[W - 1], C0)
    for _ in range(4):
        for r in range(W - 1, -1, -1):
            dL, _, dR = AR[r].shape
            Q, R = np.linalg.qr(AR[r].reshape(dL, 2 * dR).T)
            s = np.where(np.diag(R) >= 0, 1.0, -1.0)
            Q = Q * s[None, :]
            R = s[:, None] * R
            R /= (np.linalg.norm(R) / math.sqrt(dL))
            AR[r] = Q.T.reshape(Q.shape[1], 2, dR)
            rp = (r - 1) % W
            AR[rp] = np.einsum("lsr,kr->lsk", AR[rp], R)
    C0_mat = C0.copy()
    for _ in range(25):
        X = C0_mat
        for r in range(W):
            X = AL[r][:, 0, :].T @ X @ AR[r][:, 0, :] + AL[r][:, 1, :].T @ X @ AR[r][:, 1, :]
        C0_mat = X / np.linalg.norm(X)
    C = [None] * W
    C[0] = C0_mat
    for r in range(W - 1):
        C[r + 1] = AL[r][:, 0, :].T @ C[r] @ AR[r][:, 0, :] + AL[r][:, 1, :].T @ C[r] @ AR[r][:, 1, :]
        C[r + 1] /= np.linalg.norm(C[r + 1])

    def apply_1s_H(X, id_act, gen_act):
        dL, _, dR = X.shape
        X0, X1 = X[:, 0, :], X[:, 1, :]
        Y0 = np.zeros((dL, dR))
        Y1 = np.zeros((dL, dR))
        for Lw, RwT in id_act:
            Y0 += (Lw @ X0) @ RwT
            Y1 += (Lw @ X1) @ RwT
        for Lw, lst in gen_act:
            LX0, LX1 = Lw @ X0, Lw @ X1
            for RwT, op in lst:
                if op[0, 0]: Y0 += (op[0, 0] * LX0) @ RwT
                if op[0, 1]: Y0 += (op[0, 1] * LX1) @ RwT
                if op[1, 0]: Y1 += (op[1, 0] * LX0) @ RwT
                if op[1, 1]: Y1 += (op[1, 1] * LX1) @ RwT
        out = np.empty_like(X)
        out[:, 0, :] = Y0
        out[:, 1, :] = Y1
        return out

    def apply_0s_H(X, c0_act):
        Y = np.zeros_like(X)
        for Lw, RwT in c0_act:
            Y += (Lw @ X) @ RwT
        return Y

    L_inf = None
    R_inf = None
    for _ in range(N_PV_ITERS):
        rho_R = C[0] @ C[0].T
        rho_R = 0.5 * (rho_R + rho_R.T)
        rho_R /= np.trace(rho_R)
        for _ in range(12):
            X = rho_R
            for r in range(W - 1, -1, -1):
                X = AL[r][:, 0, :] @ X @ AL[r][:, 0, :].T + AL[r][:, 1, :] @ X @ AL[r][:, 1, :].T
            rho_R = 0.5 * (X + X.T)
            rho_R /= np.trace(rho_R)
        rho_L = C[0].T @ C[0]
        rho_L = 0.5 * (rho_L + rho_L.T)
        rho_L /= np.trace(rho_L)
        for _ in range(12):
            X = rho_L
            for r in range(W):
                X = AR[r][:, 0, :].T @ X @ AR[r][:, 0, :] + AR[r][:, 1, :].T @ X @ AR[r][:, 1, :]
            rho_L = 0.5 * (X + X.T)
            rho_L /= np.trace(rho_L)

        if L_inf is None:
            L_inf = np.zeros((dw, chi, chi))
        L_inf[0] = np.eye(chi)
        for k in range(25):
            Ln = L_inf
            for r in range(W):
                Ln = upd_L(Ln, AL[r], by_wl[r])
            eL = float(np.trace(Ln[1] @ rho_R))
            Ln[1] -= eL * np.eye(chi)
            Ln[0] = np.eye(chi)
            if k >= 4 and np.linalg.norm(Ln[1] - L_inf[1]) < 1e-5 * max(1.0, float(np.linalg.norm(Ln[1]))):
                L_inf = Ln
                break
            L_inf = Ln
        if R_inf is None:
            R_inf = np.zeros((dw, chi, chi))
        R_inf[1] = np.eye(chi)
        for k in range(25):
            Rn = R_inf
            for r in range(W - 1, -1, -1):
                Rn = upd_R(Rn, AR[r], by_wr[r])
            eR = float(np.trace(Rn[0] @ rho_L))
            Rn[0] -= eR * np.eye(chi)
            Rn[1] = np.eye(chi)
            if k >= 4 and np.linalg.norm(Rn[0] - R_inf[0]) < 1e-5 * max(1.0, float(np.linalg.norm(Rn[0]))):
                R_inf = Rn
                break
            R_inf = Rn
        L_envs = [L_inf]
        for r in range(W - 1):
            L_envs.append(upd_L(L_envs[-1], AL[r], by_wl[r]))
        R_envs = [None] * (W + 1)
        R_envs[W] = R_inf
        for r in range(W - 1, 0, -1):
            R_envs[r] = upd_R(R_envs[r + 1], AR[r], by_wr[r])

        AC_new, C_new = [], []
        for r in range(W):
            id_p, gen = one_site[r]
            Lm_r = L_envs[r]
            Rm_r1 = R_envs[r + 1]
            id_act = [(Lm_r[wl], Rm_r1[wr].T) for wl, wr in id_p if np.any(Lm_r[wl]) and np.any(Rm_r1[wr])]
            gen_act = []
            for wl, lst in gen:
                if np.any(Lm_r[wl]):
                    sub = [(Rm_r1[wr].T, op) for wr, op in lst if np.any(Rm_r1[wr])]
                    if sub:
                        gen_act.append((Lm_r[wl], sub))
            R_c = R_envs[r] if r > 0 else R_inf
            c0_act = [(Lm_r[w], R_c[w].T) for w in range(dw) if np.any(Lm_r[w]) and np.any(R_c[w])]
            AC0 = np.einsum("lsr,rk->lsk", AL[r], C[(r + 1) % W])
            AC_r = solve_lanczos_min(lambda v: apply_1s_H(v.reshape(chi, 2, chi), id_act, gen_act).ravel(), AC0, 12)
            C_r = solve_lanczos_min(lambda v: apply_0s_H(v.reshape(chi, chi), c0_act).ravel(), C[r], 12)
            if np.sum(AC_r * AC0) < 0:
                AC_r = -AC_r
            if np.sum(C_r * C[r]) < 0:
                C_r = -C_r
            AC_new.append(AC_r)
            C_new.append(C_r)

        AL_next, AR_next = [], []
        for r in range(W):
            rn = (r + 1) % W
            Ua, _, Vta = np.linalg.svd(AC_new[r].reshape(2 * chi, chi), full_matrices=False)
            Uc, _, Vtc = np.linalg.svd(C_new[rn], full_matrices=False)
            AL_next.append(((Ua @ Vta) @ (Uc @ Vtc).T).reshape(chi, 2, chi))
            Ub, _, Vtb = np.linalg.svd(C_new[r], full_matrices=False)
            Ud, _, Vtd = np.linalg.svd(AC_new[r].reshape(chi, 2 * chi), full_matrices=False)
            AR_next.append(((Ub @ Vtb).T @ (Ud @ Vtd)).reshape(chi, 2, chi))
        AL = periodic_qr_left(AL_next, n_pass=3)
        AR = AR_next
        C = C_new
    return periodic_qr_left(AL, n_pass=8)


def certify_kraus_norms(A_list):
    """Weyl-Higham certification of Kraus norms lambda_max(G_r) <= mu_r and site norm upper bounds."""
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    gam_chi = gamma_dec(chi)
    eta_col = Decimal(chi * chi) * DEC_ETA
    I_chi = np.eye(chi, dtype=np.float64)
    mu_r_decs = []
    a_sq_decs = []
    a_s_decs = []
    mu_col = DEC_1
    for r in range(W):
        A0, A1 = A_list[r][:, 0, :], A_list[r][:, 1, :]
        a0 = dec_fnorm_exact(A0)
        a1 = dec_fnorm_exact(A1)
        a_sq = a0 * a0 + a1 * a1
        # G_hat = fl(A0^T A0 + A1^T A1)
        P0 = A0.T @ A0
        P1 = A1.T @ A1
        G_hat = P0 + P1
        dg = gam_chi * a_sq + Decimal(2) * eta_col
        dg = dg + DEC_U * (dec_fnorm_fast(P0) + dec_fnorm_fast(P1)) + eta_col
        diff_G = dec_fnorm_exact(G_hat - I_chi) + DEC_U * dec_fnorm_fast(G_hat) + eta_col
        mu_r = DEC_1 + diff_G + dg
        mu_r_decs.append(mu_r)
        a_sq_decs.append(a_sq)
        a_s_decs.append((a0, a1))
        mu_col *= mu_r
    if mu_col > DEC_1 + Decimal("1e-8"):
        raise RuntimeError(f"Column Kraus norm too large: {mu_col}")
    return mu_r_decs, a_sq_decs, a_s_decs, mu_col


def step_push_L(L_mat, eps_L, Ar, a_sq, mu_r, gam_chi, eta_mat, fast_norm=True):
    """Exact certified forward transfer step L -> sum_s A_s^T L A_s in spectral norm."""
    getcontext().rounding = ROUND_CEILING
    A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
    m_fn = dec_fnorm_fast(L_mat) if fast_norm else dec_fnorm_exact(L_mat)
    P0 = A0.T @ L_mat
    P1 = A1.T @ L_mat
    Q0 = P0 @ A0
    Q1 = P1 @ A1
    raw = Q0 + Q1
    # Rounding of fl(A^T L A): left + right + sum + sym
    rnd = gam_chi * a_sq * m_fn * (DEC_2 + gam_chi) + Decimal(4) * eta_mat
    raw_fn = dec_fnorm_fast(raw)
    rnd = rnd + DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + eta_mat
    sym = 0.5 * (raw + raw.T)
    rnd = rnd + DEC_U * raw_fn + eta_mat
    eps_next = mu_r * eps_L + rnd
    return sym, eps_next


def step_push_R(R_mat, eps_R, Ar, a_sq, mu_r, gam_chi, eta_mat, sqrt_chi_dec, fast_norm=True):
    """Exact certified backward transfer step R -> sum_s A_s R A_s^T in nuclear norm."""
    getcontext().rounding = ROUND_CEILING
    A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
    m_fn = dec_fnorm_fast(R_mat) if fast_norm else dec_fnorm_exact(R_mat)
    P0 = A0 @ R_mat
    P1 = A1 @ R_mat
    Q0 = P0 @ A0.T
    Q1 = P1 @ A1.T
    raw = Q0 + Q1
    rnd_F = gam_chi * a_sq * m_fn * (DEC_2 + gam_chi) + Decimal(4) * eta_mat
    raw_fn = dec_fnorm_fast(raw)
    rnd_F = rnd_F + DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + eta_mat
    sym = 0.5 * (raw + raw.T)
    rnd_F = rnd_F + DEC_U * raw_fn + eta_mat
    eps_next = mu_r * eps_R + sqrt_chi_dec * rnd_F
    return sym, eps_next


def rescale_pow2(M, eps):
    """Exact power-of-2 exponent shift keeping Tr(M) in [0.5, 1.0) with ZERO mantissa rounding error."""
    getcontext().rounding = ROUND_CEILING
    tr = float(np.trace(M))
    if not (math.isfinite(tr) and tr > 0.0):
        raise RuntimeError(f"Non-positive environment trace during rescale: {tr}")
    _, exp_k = math.frexp(tr)
    if exp_k == 0:
        return M, eps
    fac_f = math.ldexp(1.0, -exp_k)
    fac_d = DEC_2 ** (-exp_k)
    return M * fac_f, eps * fac_d


def certified_sym_norms(M, chi):
    """Backward-certified spectral ||M||_2 and nuclear ||M||_1 bounds via explicit Hoffman-Wielandt residual."""
    getcontext().rounding = ROUND_CEILING
    I_chi = np.eye(chi, dtype=np.float64)
    gam_chi = gamma_dec(chi)
    eta_mat = Decimal(chi * chi) * DEC_ETA
    ev, V = np.linalg.eigh(M)
    v_fn = dec_fnorm_fast(V)
    lam_fn = dec_fnorm_fast(ev)
    VtV = V.T @ V
    orth = (
        dec_fnorm_fast(VtV - I_chi)
        + gam_chi * v_fn * v_fn
        + DEC_U * dec_fnorm_fast(VtV)
        + DEC_2 * eta_mat
    )
    if orth >= Decimal("0.1"):
        raise RuntimeError(f"Eigenvector matrix not nearly orthogonal: orth={orth}")
    V_ev = V * ev[None, :]
    rec = V_ev @ V.T
    fl_rec = gam_chi * dec_fnorm_fast(V_ev) * v_fn + DEC_U * lam_fn * v_fn + DEC_2 * eta_mat
    delta_F = (
        dec_fnorm_fast(M - rec)
        + DEC_U * dec_fnorm_fast(M)
        + fl_rec
        + orth * (DEC_2 + orth) * lam_fn
        + eta_mat
    )
    n2 = max(abs(dec_ceil(ev[0])), abs(dec_ceil(ev[-1]))) + delta_F
    acc = DEC_0
    for v in ev:
        acc += abs(Decimal.from_float(float(v)))
    n1 = acc + Decimal(chi).sqrt() * delta_F
    return n2, n1


def compute_bulk_references(A_list):
    """Construct float64 bulk reference pair (L_ref, R_ref >= 0) with backward-certified ||L_ref||_2, ||R_ref||_1."""
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    R_tmp = np.eye(chi, dtype=np.float64) / chi
    for _ in range(90):
        X = R_tmp
        for r in range(W - 1, -1, -1):
            Ar = A_list[r]
            X = Ar[:, 0, :] @ X @ Ar[:, 0, :].T + Ar[:, 1, :] @ X @ Ar[:, 1, :].T
        X = 0.5 * (X + X.T)
        R_tmp = X / np.trace(X)
    ev_r, U_r = np.linalg.eigh(R_tmp)
    ev_clip = np.maximum(ev_r, 0.0)
    ev_clip /= np.sum(ev_clip)
    R_ref = (U_r * ev_clip[None, :]) @ U_r.T
    R_ref = 0.5 * (R_ref + R_ref.T)
    fn_R = dec_fnorm_exact(R_ref)
    _, norm1_R = certified_sym_norms(R_ref, chi)

    L_ref = np.eye(chi, dtype=np.float64)
    for _ in range(45):
        X = L_ref
        for r in range(W):
            Ar = A_list[r]
            X = Ar[:, 0, :].T @ X @ Ar[:, 0, :] + Ar[:, 1, :].T @ X @ Ar[:, 1, :]
        X = 0.5 * (X + X.T)
        L_ref = X / (np.trace(X) / chi)
    tr_lr = float(np.trace(L_ref @ R_ref))
    if not (math.isfinite(tr_lr) and tr_lr > 0.0):
        raise RuntimeError(f"Bulk reference overlap non-positive: {tr_lr}")
    L_ref = 0.5 * (L_ref / tr_lr + (L_ref / tr_lr).T)
    fn_L = dec_fnorm_exact(L_ref)
    norm2_L, _ = certified_sym_norms(L_ref, chi)
    return L_ref, R_ref, norm2_L, norm1_R, fn_L, fn_R


def certified_trace_inner(L_mat, R_mat, fn_L, fn_R, chi):
    """Lower and upper Decimal bounds on Tr(L_mat @ R_mat) plus rounding error."""
    getcontext().rounding = ROUND_CEILING
    tr_raw = Decimal.from_float(float(np.sum(L_mat * R_mat)))
    delta = gamma_dec(chi * chi + 1) * fn_L * fn_R + Decimal(chi * chi) * DEC_ETA
    return tr_raw - delta, tr_raw + delta, delta


def certified_spectral_norm_sym(M, eps_M, chi):
    """Exact Decimal upper bound on ||M_exact||_2 via Hoffman-Wielandt residual check."""
    getcontext().rounding = ROUND_CEILING
    n2, _ = certified_sym_norms(M, chi)
    return n2 + eps_M


def certified_nuclear_norm_sym(M, eps_M_1norm, chi, sqrt_chi):
    """Exact Decimal upper bound on ||M_exact||_1 via Hoffman-Wielandt residual check."""
    getcontext().rounding = ROUND_CEILING
    _, n1 = certified_sym_norms(M, chi)
    return n1 + eps_M_1norm


def certified_rdm_mitm(L_hat, R_hat, eps_L, eps_R, norm2_L, norm1_R,
                       col_start, col_end, site_list, A_list, mu_r_decs, a_sq_decs, mu_col_dec):
    """
    Certified Meet-in-the-Middle contraction for local k-qubit RDM across columns [col_start, col_end).
    Returns (rho_hat, eps_rho_1norm, z_hat_dec, eps_z_dec, raw_err_F).
    """
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    m_cols = col_end - col_start
    gam_chi = gamma_dec(chi)
    gam_2 = gamma_dec(2)
    eta_mat = Decimal(chi * chi) * DEC_ETA
    pos_list = sorted([((c - col_start) * W + r, idx) for idx, (c, r) in enumerate(site_list)])
    k = len(site_list)
    kL = (k + 1) // 2
    lo_sp = pos_list[kL - 1][0] + 1
    hi_sp = pos_list[kL][0] if kL < k else m_cols * W
    split_pos = min(hi_sp, max(lo_sp, (m_cols * W) // 2))
    left_set = {p for p, _ in pos_list[:kL]}
    right_set = {p for p, _ in pos_list[kL:]}

    TL = L_hat.reshape(1, 1, chi, chi)
    eps_TL = DEC_0
    for pos in range(split_pos):
        r = pos % W
        Ar = A_list[r]
        A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
        m = TL.shape[0]
        n_blk = m * m
        tl_fn = dec_fnorm_fast(TL)
        if pos in left_set:
            T_out = np.empty((m, 2, m, 2, chi, chi), dtype=np.float64)
            # Track per-branch matmul rounding across 4*(m^2) blocks
            rnd_blk = gam_chi * a_sq_decs[r] * tl_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            for s, As in ((0, A0), (1, A1)):
                P = np.matmul(As.T, TL)
                for t, At in ((0, A0), (1, A1)):
                    T_out[:, s, :, t] = np.matmul(P, At)
            TL = T_out.reshape(m * 2, m * 2, chi, chi)
            eps_TL = DEC_2 * mu_r_decs[r] * eps_TL + DEC_2 * rnd_blk
        else:
            TL_b = TL.reshape(n_blk, chi, chi)
            P0 = np.matmul(A0.T, TL_b)
            P1 = np.matmul(A1.T, TL_b)
            Q0 = np.matmul(P0, A0)
            Q1 = np.matmul(P1, A1)
            raw = Q0 + Q1
            rnd = gam_chi * a_sq_decs[r] * tl_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            rnd += DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + Decimal(n_blk) * eta_mat
            TL = raw.reshape(m, m, chi, chi)
            eps_TL = DEC_SQRT2_CEIL * mu_r_decs[r] * eps_TL + rnd

    TR = R_hat.reshape(1, 1, chi, chi)
    eps_TR = DEC_0
    for pos in range(m_cols * W - 1, split_pos - 1, -1):
        r = pos % W
        Ar = A_list[r]
        A0, A1 = Ar[:, 0, :], Ar[:, 1, :]
        m = TR.shape[0]
        n_blk = m * m
        tr_fn = dec_fnorm_fast(TR)
        if pos in right_set:
            T_out = np.empty((2, m, 2, m, chi, chi), dtype=np.float64)
            rnd_blk = gam_chi * a_sq_decs[r] * tr_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            for s, As in ((0, A0), (1, A1)):
                P = np.matmul(As, TR)
                for t, At in ((0, A0), (1, A1)):
                    T_out[s, :, t, :] = np.matmul(P, At.T)
            TR = T_out.reshape(2 * m, 2 * m, chi, chi)
            eps_TR = DEC_2 * mu_r_decs[r] * eps_TR + DEC_2 * rnd_blk
        else:
            TR_b = TR.reshape(n_blk, chi, chi)
            P0 = np.matmul(A0, TR_b)
            P1 = np.matmul(A1, TR_b)
            Q0 = np.matmul(P0, A0.T)
            Q1 = np.matmul(P1, A1.T)
            raw = Q0 + Q1
            rnd = gam_chi * a_sq_decs[r] * tr_fn * (DEC_2 + gam_chi) + Decimal(4 * n_blk) * eta_mat
            rnd += DEC_U * (dec_fnorm_fast(Q0) + dec_fnorm_fast(Q1)) + Decimal(n_blk) * eta_mat
            TR = raw.reshape(m, m, chi, chi)
            eps_TR = DEC_SQRT2_CEIL * mu_r_decs[r] * eps_TR + rnd

    tl_fn_f = dec_fnorm_fast(TL)
    tr_fn_f = dec_fnorm_fast(TR)
    dim_rho = 1 << k
    F_hat = np.einsum("abij,cdij->acbd", TL, TR).reshape(dim_rho, dim_rho)
    order_seen = [idx for _, idx in pos_list]
    inv_perm = [0] * k
    for cur, tgt in enumerate(order_seen):
        inv_perm[tgt] = cur
    F_hat = np.transpose(F_hat.reshape((2,) * k + (2,) * k), inv_perm + [k + p for p in inv_perm]).reshape(dim_rho, dim_rho)

    # Trace-norm bound on unnormalized matrix F_hat - F_exact:
    # 1. Internal MITM rounding: ||F_hat - F(L_hat, R_hat)||_1 <= sqrt(2^k) * ||F_hat - F(L_hat, R_hat)||_F
    sqrt_dim_k = Decimal(dim_rho).sqrt()
    rnd_stitch = gamma_dec(chi * chi) * tl_fn_f * tr_fn_f + Decimal(dim_rho * dim_rho) * eta_mat
    err_F_mitm_F = eps_TL * tr_fn_f + (tl_fn_f + eps_TL) * eps_TR + rnd_stitch
    err_env_1 = (mu_col_dec ** m_cols) * (eps_L * norm1_R + (norm2_L + eps_L) * eps_R)
    delta_unnorm_1 = sqrt_dim_k * err_F_mitm_F + err_env_1

    z_hat_f = float(np.trace(F_hat))
    z_hat_d = Decimal.from_float(z_hat_f)
    rnd_z = gamma_dec(dim_rho) * Decimal.from_float(abs(z_hat_f)) + Decimal(dim_rho) * DEC_ETA
    delta_Z = delta_unnorm_1 + rnd_z
    z_lo = z_hat_d - delta_Z
    if z_lo <= DEC_0:
        raise RuntimeError(f"Unnormalized partition denominator not strictly positive: z_hat={z_hat_d}, dZ={delta_Z}")
    rho_hat = F_hat / z_hat_f
    rho_hat = 0.5 * (rho_hat + rho_hat.T)
    _, rho_1norm_ub = certified_sym_norms(rho_hat, dim_rho)
    norm_div_err = DEC_U * rho_1norm_ub + Decimal(dim_rho * dim_rho) * DEC_ETA
    sym_rho_err = DEC_U * rho_1norm_ub + Decimal(dim_rho * dim_rho) * DEC_ETA
    eps_rho_1 = (delta_unnorm_1 + delta_Z * rho_1norm_ub) / z_lo + norm_div_err + sym_rho_err
    return rho_hat, eps_rho_1, z_hat_d, delta_unnorm_1, sqrt_dim_k * err_F_mitm_F, rho_1norm_ub


def active_cone_and_op(bond_type, c, W, L, hp_f, hm_f, dh_p, dh_m, hn_p, hn_m, u_floats, u_deltas, u_fnorms):
    """
    Determine exact causal cone (top-strip and bot-strip local sites + dressed operator)
    for ANY bond at column c in [0, L-1].
    Note: L1 acts on (a_k, b_k) for k in 1..L-2; L2 on (b_k, a_{k+1}) for k in 1..L-3; L3 on (a_k, b_k) for k in 1..L-2.
    All seam-crossing tile bonds between col L-1 and col 0' have NO active gates.
    """
    # Tag physical sites globally as ("T", c, r) [strip below seam] or ("B", c, r) [strip above seam].
    # Seam couples a_k = ("T", k, W-1) and b_k = ("B", k, 0).
    if bond_type == "V":
        r = c[1]; c0 = c[0]
        if r == 0:
            target = [("B", c0, 0), ("B", c0, 1)]
        else:
            target = [("T", c0, r), ("T", c0, r + 1)]
        op_f, dh, hn = hm_f, dh_m, hn_m
    elif bond_type == "SV":
        c0 = c[0]
        target = [("T", c0, W - 1), ("B", c0, 0)]
        op_f, dh, hn = hm_f, dh_m, hn_m
    elif bond_type == "H":
        c0, r = c
        if r == 0:
            target = [("B", c0, 0), ("B", c0 + 1, 0)]
        else:
            target = [("T", c0, r), ("T", c0 + 1, r)]
        op_f, dh, hn = hp_f, dh_p, hn_p
    elif bond_type == "D":
        c0, r = c
        if r == 0:
            target = [("B", c0 + 1, 0), ("B", c0, 1)]
        else:
            target = [("T", c0 + 1, r), ("T", c0, r + 1)]
        op_f, dh, hn = hp_f, dh_p, hn_p
    elif bond_type == "SD":
        c0 = c[0]
        target = [("T", c0 + 1, W - 1), ("B", c0, 0)]
        op_f, dh, hn = hp_f, dh_p, hn_p
    else:
        raise RuntimeError(f"Unknown bond_type: {bond_type}")

    active = set(target)
    g3 = []
    for k in range(1, L - 1):
        pair = (("T", k, W - 1), ("B", k, 0))
        if active.intersection(pair):
            g3.append(pair)
    for pair in g3:
        active.update(pair)
    g2 = []
    for k in range(1, L - 2):
        pair = (("B", k, 0), ("T", k + 1, W - 1))
        if active.intersection(pair):
            g2.append(pair)
    for pair in g2:
        active.update(pair)
    g1 = []
    for k in range(1, L - 1):
        pair = (("T", k, W - 1), ("B", k, 0))
        if active.intersection(pair):
            g1.append(pair)
    for pair in g1:
        active.update(pair)

    top_sites = sorted([(s[1], s[2]) for s in active if s[0] == "T"])
    bot_sites = sorted([(s[1], s[2]) for s in active if s[0] == "B"])
    ordered = [("T", col, row) for (col, row) in top_sites] + [("B", col, row) for (col, row) in bot_sites]
    idx_map = {s: i for i, s in enumerate(ordered)}
    nq = len(ordered)
    gate_layers = (
        (2, tuple((idx_map[p], idx_map[q]) for p, q in g3)),
        (1, tuple((idx_map[p], idx_map[q]) for p, q in g2)),
        (0, tuple((idx_map[p], idx_map[q]) for p, q in g1)),
    )
    key_t = (bond_type, nq, idx_map[target[0]], idx_map[target[1]], gate_layers)
    return top_sites, bot_sites, target, idx_map, gate_layers, op_f, dh, hn, nq, key_t


def kron_bond_eval(rho_top, eps_top, rho_bot, eps_bot, O_f, eps_O, op_exact_norm=Decimal("0.75")):
    """Certified upper bound on Tr(O_exact (rho_top kron rho_bot))."""
    getcontext().rounding = ROUND_CEILING
    if rho_top is not None and rho_bot is not None:
        rho_full = np.kron(rho_top, rho_bot)
        nt, nb = rho_top.shape[0], rho_bot.shape[0]
        r1t = Decimal(nt).sqrt() * dec_fnorm_fast(rho_top)
        r1b = Decimal(nb).sqrt() * dec_fnorm_fast(rho_bot)
        rnd_kron = gamma_dec(2) * r1t * r1b + Decimal(nt * nb) * DEC_ETA
        eps_rho = eps_top * (r1b + eps_bot) + r1t * eps_bot + rnd_kron
    elif rho_top is not None:
        rho_full = rho_top
        eps_rho = eps_top
    else:
        rho_full = rho_bot
        eps_rho = eps_bot
    dim = rho_full.shape[0]
    val_f = float(np.sum(O_f * rho_full))
    val_d = Decimal.from_float(val_f)
    o_fn = dec_fnorm_fast(O_f)
    r_fn = dec_fnorm_fast(rho_full)
    rnd_tr = gamma_dec(dim * dim + 1) * o_fn * r_fn + Decimal(dim * dim) * DEC_ETA
    tot_err = op_exact_norm * eps_rho + eps_O * (Decimal(dim).sqrt() * r_fn + eps_rho) + rnd_tr
    return val_f, val_d + tot_err


def certify_strip(A_list, L=L_STRIP, K_L=K_LEFT, K_R=K_RIGHT, j_L=J_LEFT, j_R=J_RIGHT,
                  p18_num=P18_NUM, p18_den=P18_DEN, return_bonds=False, K_sweep=K_SWEEP):
    getcontext().rounding = ROUND_CEILING
    W = len(A_list)
    chi = A_list[0].shape[0]
    sqrt_chi = Decimal(chi).sqrt()
    gam_chi = gamma_dec(chi)
    eta_mat = Decimal(chi * chi) * DEC_ETA

    u1, u2, u3, u_deltas, u_fnorms = verify_exact_gates(p18_num, p18_den)
    u_floats = (u1, u2, u3)
    hp_f, hm_f, dh_p, dh_m, hn_p, hn_m = make_twisted_ops()
    mu_r_decs, a_sq_decs, _, mu_col = certify_kraus_norms(A_list)
    L_ref, R_ref, norm2_Lref, norm1_Rref, fn_Lref, fn_Rref = compute_bulk_references(A_list)

    bdy_keep_L = min(L, K_L + 4)
    bdy_keep_R = max(0, L - K_R - 4)
    R_bdy = {}
    L_bdy = {}
    d_R = [None] * (L + 1)
    d_L = [None] * (L + 1)

    if L > 2 * K_sweep and K_sweep >= max(K_L, K_R) + 4:
        # 1. Exact 1-column fixed-point residuals for L_ref and R_ref
        L1, eL1 = L_ref.copy(), DEC_0
        for r in range(W):
            L1, eL1 = step_push_L(L1, eL1, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat)
        dL_fp = L1 - L_ref
        r_sub_L = DEC_U * dec_fnorm_fast(dL_fp) + eta_mat
        dL_fp = 0.5 * (dL_fp + dL_fp.T)
        r_sym_L = DEC_U * dec_fnorm_fast(dL_fp) + eta_mat
        r_fp_L = certified_spectral_norm_sym(dL_fp, eL1 + r_sub_L + r_sym_L, chi)

        R1, eR1 = R_ref.copy(), DEC_0
        for r in range(W - 1, -1, -1):
            R1, eR1 = step_push_R(R1, eR1, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat, sqrt_chi)
        dR_fp = R1 - R_ref
        r_sub_R = DEC_U * dec_fnorm_fast(dR_fp) + eta_mat
        dR_fp = 0.5 * (dR_fp + dR_fp.T)
        r_sym_R = DEC_U * dec_fnorm_fast(dR_fp) + eta_mat
        r_fp_R = certified_nuclear_norm_sym(dR_fp, eR1 + sqrt_chi * (r_sub_R + r_sym_R), chi, sqrt_chi)

        # 2. Left cap forward sweep (c = 0 .. K_sweep - 1) + exact scalar induction
        L_cur = np.zeros((chi, chi), dtype=np.float64)
        L_cur[j_L, j_L] = 1.0
        eps_L_cur = DEC_0
        L_bdy[0] = (L_cur.copy(), DEC_0, DEC_1, DEC_1)
        for c in range(K_sweep):
            for r in range(W):
                L_cur, eps_L_cur = step_push_L(L_cur, eps_L_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat)
            L_cur, eps_L_cur = rescale_pow2(L_cur, eps_L_cur)
            c1 = c + 1
            if c1 <= bdy_keep_L:
                L_bdy[c1] = (L_cur.copy(), eps_L_cur, dec_fnorm_fast(L_cur), certified_spectral_norm_sym(L_cur, eps_L_cur, chi))
            if c1 >= K_L - 4:
                alpha_hat = float(np.sum(L_cur * R_ref))
                if not (math.isfinite(alpha_hat) and alpha_hat > 0.0):
                    raise RuntimeError(f"Non-positive bulk L overlap alpha at c={c1}: {alpha_hat}")
                alpha_d = Decimal.from_float(alpha_hat)
                L_til = L_cur / alpha_hat
                eps_L_til = eps_L_cur / alpha_d + DEC_U * dec_fnorm_fast(L_til) + eta_mat
                diff_L = L_til - L_ref
                rnd_sub_l = DEC_U * dec_fnorm_fast(diff_L) + eta_mat
                diff_L = 0.5 * (diff_L + diff_L.T)
                rnd_sym_l = DEC_U * dec_fnorm_fast(diff_L) + eta_mat
                d_L[c1] = dec_fnorm_fast(diff_L) + rnd_sub_l + rnd_sym_l + eps_L_til
        for c1 in range(K_sweep + 1, L - K_R + 1):
            d_L[c1] = mu_col * d_L[c1 - 1] + r_fp_L

        # 3. Right cap backward sweep (c = L - 1 down to L - K_sweep) + exact scalar induction
        R_cur = np.zeros((chi, chi), dtype=np.float64)
        R_cur[j_R, j_R] = 1.0
        eps_R_cur = DEC_0
        R_bdy[L] = (R_cur.copy(), DEC_0, DEC_1, DEC_1)
        for c in range(L - 1, L - K_sweep - 1, -1):
            for r in range(W - 1, -1, -1):
                R_cur, eps_R_cur = step_push_R(R_cur, eps_R_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat, sqrt_chi)
            R_cur, eps_R_cur = rescale_pow2(R_cur, eps_R_cur)
            if c >= bdy_keep_R:
                R_bdy[c] = (R_cur.copy(), eps_R_cur, dec_fnorm_fast(R_cur), certified_nuclear_norm_sym(R_cur, eps_R_cur, chi, sqrt_chi))
            if c <= L - K_R + 4:
                beta_hat = float(np.sum(L_ref * R_cur))
                if not (math.isfinite(beta_hat) and beta_hat > 0.0):
                    raise RuntimeError(f"Non-positive bulk R overlap beta at c={c}: {beta_hat}")
                beta_d = Decimal.from_float(beta_hat)
                R_til = R_cur / beta_hat
                eps_R_til = eps_R_cur / beta_d + sqrt_chi * (DEC_U * dec_fnorm_fast(R_til) + eta_mat)
                diff_R = R_til - R_ref
                rnd_sub_r = DEC_U * dec_fnorm_fast(diff_R) + eta_mat
                diff_R = 0.5 * (diff_R + diff_R.T)
                rnd_sym_r = DEC_U * dec_fnorm_fast(diff_R) + eta_mat
                d_R[c] = sqrt_chi * (dec_fnorm_fast(diff_R) + rnd_sub_r + rnd_sym_r) + eps_R_til
        for c in range(L - K_sweep - 1, K_L - 1, -1):
            d_R[c] = mu_col * d_R[c + 1] + r_fp_R

        # 4. Right-boundary L_bdy[c] (c = bdy_keep_R .. L) anchored at L_ref with error d_L[c0]
        c0 = bdy_keep_R
        L_cur = L_ref.copy()
        eps_L_cur = d_L[c0]
        L_bdy[c0] = (L_cur.copy(), eps_L_cur, fn_Lref, norm2_Lref + eps_L_cur)
        for c in range(c0, L):
            for r in range(W):
                L_cur, eps_L_cur = step_push_L(L_cur, eps_L_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat)
            L_cur, eps_L_cur = rescale_pow2(L_cur, eps_L_cur)
            L_bdy[c + 1] = (L_cur.copy(), eps_L_cur, dec_fnorm_fast(L_cur), certified_spectral_norm_sym(L_cur, eps_L_cur, chi))

        # 5. Left-boundary R_bdy[c] (c = bdy_keep_L down to 0) anchored at R_ref with error d_R[c1]
        c1 = bdy_keep_L
        R_cur = R_ref.copy()
        eps_R_cur = d_R[c1]
        R_bdy[c1] = (R_cur.copy(), eps_R_cur, fn_Rref, norm1_Rref + eps_R_cur)
        for c in range(c1 - 1, -1, -1):
            for r in range(W - 1, -1, -1):
                R_cur, eps_R_cur = step_push_R(R_cur, eps_R_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat, sqrt_chi)
            R_cur, eps_R_cur = rescale_pow2(R_cur, eps_R_cur)
            R_bdy[c] = (R_cur.copy(), eps_R_cur, dec_fnorm_fast(R_cur), certified_nuclear_norm_sym(R_cur, eps_R_cur, chi, sqrt_chi))

        # 6. Midpoint partition positivity check
        c_mid = L // 2
        z_ref_lo, _, _ = certified_trace_inner(L_ref, R_ref, fn_Lref, fn_Rref, chi)
        z_lo_m = z_ref_lo - (d_L[c_mid] * norm1_Rref + (norm2_Lref + d_L[c_mid]) * d_R[c_mid])
        if z_lo_m <= DEC_0:
            raise RuntimeError(f"Midpoint partition function Z_lo <= 0: {z_lo_m}")
    else:
        # Single streaming backward sweep R[L] -> R[0]
        R_cur = np.zeros((chi, chi), dtype=np.float64)
        R_cur[j_R, j_R] = 1.0
        eps_R_cur = DEC_0
        R_bdy[L] = (R_cur.copy(), eps_R_cur, DEC_1, DEC_1)

        for c in range(L - 1, -1, -1):
            for r in range(W - 1, -1, -1):
                R_cur, eps_R_cur = step_push_R(R_cur, eps_R_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat, sqrt_chi)
            R_cur, eps_R_cur = rescale_pow2(R_cur, eps_R_cur)
            if c <= bdy_keep_L or c >= bdy_keep_R or c == L // 2:
                R_bdy[c] = (R_cur.copy(), eps_R_cur, dec_fnorm_fast(R_cur), certified_nuclear_norm_sym(R_cur, eps_R_cur, chi, sqrt_chi))
            if K_L <= c <= L - K_R + 4:
                beta_hat = float(np.sum(L_ref * R_cur))
                if not (math.isfinite(beta_hat) and beta_hat > 0.0):
                    raise RuntimeError(f"Non-positive bulk R overlap beta at c={c}: {beta_hat}")
                beta_d = Decimal.from_float(beta_hat)
                R_til = R_cur / beta_hat
                eps_R_til = eps_R_cur / beta_d + sqrt_chi * (DEC_U * dec_fnorm_fast(R_til) + eta_mat)
                diff_R = R_til - R_ref
                rnd_sub_r = DEC_U * dec_fnorm_fast(diff_R) + eta_mat
                diff_R = 0.5 * (diff_R + diff_R.T)
                rnd_sym_r = DEC_U * dec_fnorm_fast(diff_R) + eta_mat
                d_R[c] = sqrt_chi * (dec_fnorm_fast(diff_R) + rnd_sub_r + rnd_sym_r) + eps_R_til

        # Single streaming forward sweep L[0] -> L[L]
        L_cur = np.zeros((chi, chi), dtype=np.float64)
        L_cur[j_L, j_L] = 1.0
        eps_L_cur = DEC_0
        L_bdy[0] = (L_cur.copy(), eps_L_cur, DEC_1, DEC_1)

        for c in range(L):
            for r in range(W):
                L_cur, eps_L_cur = step_push_L(L_cur, eps_L_cur, A_list[r], a_sq_decs[r], mu_r_decs[r], gam_chi, eta_mat)
            L_cur, eps_L_cur = rescale_pow2(L_cur, eps_L_cur)
            c1 = c + 1
            if c1 <= bdy_keep_L or c1 >= bdy_keep_R:
                L_bdy[c1] = (L_cur.copy(), eps_L_cur, dec_fnorm_fast(L_cur), certified_spectral_norm_sym(L_cur, eps_L_cur, chi))
            if c1 == L // 2:
                n2L_mid = L_bdy[c1][3] if c1 in L_bdy else certified_spectral_norm_sym(L_cur, eps_L_cur, chi)
                z_lo_m, _, _ = certified_trace_inner(L_cur, R_bdy[c1][0], dec_fnorm_fast(L_cur), R_bdy[c1][2], chi)
                z_lo_m -= eps_L_cur * R_bdy[c1][3] + n2L_mid * R_bdy[c1][1]
                if z_lo_m <= DEC_0:
                    raise RuntimeError(f"Midpoint partition function Z_lo <= 0: {z_lo_m}")
            if K_L - 4 <= c1 <= L - K_R:
                alpha_hat = float(np.sum(L_cur * R_ref))
                if not (math.isfinite(alpha_hat) and alpha_hat > 0.0):
                    raise RuntimeError(f"Non-positive bulk L overlap alpha at c={c1}: {alpha_hat}")
                alpha_d = Decimal.from_float(alpha_hat)
                L_til = L_cur / alpha_hat
                eps_L_til = eps_L_cur / alpha_d + DEC_U * dec_fnorm_fast(L_til) + eta_mat
                diff_L = L_til - L_ref
                rnd_sub_l = DEC_U * dec_fnorm_fast(diff_L) + eta_mat
                diff_L = 0.5 * (diff_L + diff_L.T)
                rnd_sym_l = DEC_U * dec_fnorm_fast(diff_L) + eta_mat
                d_L[c1] = dec_fnorm_fast(diff_L) + rnd_sub_l + rnd_sym_l + eps_L_til

    tot_hi = DEC_0
    tot_f = 0.0
    bonds_out = []

    rdm_cache = {}
    op_cache = {}

    def get_single_strip_rdm(c_start, c_end, site_list):
        key = (c_start, c_end, tuple(site_list))
        cached = rdm_cache.get(key)
        if cached is not None:
            return cached
        Lm, eL, _, n2L = L_bdy[c_start]
        Rm, eR, _, n1R = R_bdy[c_end]
        rho, e_rho, _, _, _, _ = certified_rdm_mitm(
            Lm, Rm, eL, eR, n2L, n1R, c_start, c_end, site_list, A_list, mu_r_decs, a_sq_decs, mu_col
        )
        rdm_cache[key] = (rho, e_rho)
        return rho, e_rho

    def eval_bdy_bond(btype, arg):
        top_sites, bot_sites, target, idx_map, gate_layers, op_f, dh, hn, nq, op_key = active_cone_and_op(
            btype, arg, W, L, hp_f, hm_f, dh_p, dh_m, hn_p, hn_m, u_floats, u_deltas, u_fnorms
        )
        op_val = op_cache.get(op_key)
        if op_val is None:
            op_val = build_dressed_op(
                op_f, dh, hn, (idx_map[target[0]], idx_map[target[1]]), gate_layers, u_floats, u_deltas, u_fnorms, nq
            )
            op_cache[op_key] = op_val
        O_f, eps_O = op_val
        rho_t, eps_t = (None, DEC_0)
        if top_sites:
            cs, ce = min(s[0] for s in top_sites), max(s[0] for s in top_sites) + 1
            rho_t, eps_t = get_single_strip_rdm(cs, ce, top_sites)
        rho_b, eps_b = (None, DEC_0)
        if bot_sites:
            cs, ce = min(s[0] for s in bot_sites), max(s[0] for s in bot_sites) + 1
            rho_b, eps_b = get_single_strip_rdm(cs, ce, bot_sites)
        vf, vd = kron_bond_eval(rho_t, eps_t, rho_b, eps_b, O_f, eps_O)
        return vf, vd

    # 1. Boundary columns left (0..K_L-1) and right (L-K_R..L-1)
    # Note: for c == L-1, H, D, SD cross to tile+1 col 0 (no active gates, product of 1-site RDMs!)
    bdy_cols = list(range(0, min(K_L, L))) + [c for c in range(max(K_L, L - K_R), L)]
    for c in bdy_cols:
        for r in range(W - 1):
            vf, vd = eval_bdy_bond("V", (c, r))
            tot_f += vf; tot_hi += vd
            if return_bonds: bonds_out.append(("V", c, r, vf, vd))
        vf, vd = eval_bdy_bond("SV", (c,))
        tot_f += vf; tot_hi += vd
        if return_bonds: bonds_out.append(("SV", c, W - 1, vf, vd))

        if c < L - 1:
            for r in range(W):
                vf, vd = eval_bdy_bond("H", (c, r))
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("H", c, r, vf, vd))
            for r in range(W - 1):
                vf, vd = eval_bdy_bond("D", (c, r))
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("D", c, r, vf, vd))
            vf, vd = eval_bdy_bond("SD", (c,))
            tot_f += vf; tot_hi += vd
            if return_bonds: bonds_out.append(("SD", c, W - 1, vf, vd))
        else:
            # Crossing bonds between col L-1 (tile x) and col 0 (tile x+1): 0 active gates!
            for r in range(W):
                rL, eL_1 = get_single_strip_rdm(L - 1, L, [(L - 1, r)])
                rR, eR_1 = get_single_strip_rdm(0, 1, [(0, r)])
                vf, vd = kron_bond_eval(rL, eL_1, rR, eR_1, hp_f, dh_p)
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("HX", L - 1, r, vf, vd))
            for r in range(W - 1):
                r0, e0_1 = get_single_strip_rdm(0, 1, [(0, r)])
                r1, e1_1 = get_single_strip_rdm(L - 1, L, [(L - 1, r + 1)])
                vf, vd = kron_bond_eval(r0, e0_1, r1, e1_1, hp_f, dh_p)
                tot_f += vf; tot_hi += vd
                if return_bonds: bonds_out.append(("DX", L - 1, r, vf, vd))
            r0, e0_1 = get_single_strip_rdm(0, 1, [(0, W - 1)])
            r1, e1_1 = get_single_strip_rdm(L - 1, L, [(L - 1, 0)])
            vf, vd = kron_bond_eval(r0, e0_1, r1, e1_1, hp_f, dh_p)
            tot_f += vf; tot_hi += vd
            if return_bonds: bonds_out.append(("SDX", L - 1, W - 1, vf, vd))

    # 2. Bulk columns c in [K_L, L - K_R - 1] evaluated at bulk reference (L_ref, R_ref) + certified d_L/d_R shift
    bulk_cols = list(range(K_L, L - K_R))
    if bulk_cols:
        # Build canonical bulk operators (local cell c0..c0+3 mapped to 0..3)
        def ref_rdm(m_cols, sites):
            rho, e_mitm_1, z_hat_d, delta_u_ref, mitm_1, r_1ub = certified_rdm_mitm(
                L_ref, R_ref, DEC_0, DEC_0, norm2_Lref, norm1_Rref, 0, m_cols, sites, A_list, mu_r_decs, a_sq_decs, mu_col
            )
            dim_r = 1 << len(sites)
            rnd_z = gamma_dec(dim_r) * z_hat_d + Decimal(dim_r) * DEC_ETA
            rnd_d = DEC_U * r_1ub * Decimal(2) + Decimal(2 * dim_r * dim_r) * DEC_ETA
            return rho, mitm_1, z_hat_d, r_1ub, rnd_z, rnd_d, (mu_col ** m_cols)

        def bulk_col_shift(info_t, info_b, dL_1, dR_1, dL_2=None, dR_2=None):
            # Convert per-column boundary distance (dL, dR) on single strip(s) into ||rho_exact - rho_ref||_1
            def one_strip_err(info, dl, dr):
                rho, mitm_1, z_hat_d, r_1ub, rnd_z, rnd_d, mc = info
                d_env = mc * (dl * norm1_Rref + (norm2_Lref + dl) * dr)
                d_un = mitm_1 + d_env
                dZ = d_un + rnd_z
                zlo = z_hat_d - dZ
                if zlo <= DEC_0:
                    raise RuntimeError("Bulk column partition check failed")
                return rho, r_1ub, (d_un + dZ * r_1ub) / zlo + rnd_d
            rt, r1t, et = one_strip_err(info_t, dL_1, dR_1)
            if info_b is None:
                return et
            dl_b = dL_1 if dL_2 is None else dL_2
            dr_b = dR_1 if dR_2 is None else dR_2
            rb, r1b, eb = one_strip_err(info_b, dl_b, dr_b)
            return et * (r1b + eb) + r1t * eb + gamma_dec(2) * r1t * r1b + Decimal(rt.shape[0] * rb.shape[0]) * DEC_ETA

        # Precompute reference single-strip RDMs & dressed bulk operators
        # For bulk col c: window for seam 8q is (c-1..c+2) -> m=4 starting at c-1
        r_top4 = ref_rdm(4, [(0, W - 1), (1, W - 1), (2, W - 1), (3, W - 1)])
        r_bot4 = ref_rdm(4, [(0, 0), (1, 0), (2, 0), (3, 0)])
        U8_gl = [
            (2, [(1, 5), (2, 6)]),
            (1, [(4, 1), (5, 2), (6, 3)]),
            (0, [(0, 4), (1, 5), (2, 6), (3, 7)]),
        ]
        # Build sum H8 = sv(1,5) + sd(2,5) + h(1,2) + bh(5,6)? Wait: BH(5,6) is b_1-b_2 which belongs to strip ABOVE!
        # DO NOT DOUBLE-COUNT row 0 horizontal bonds!
        # Row-0 horizontal bonds (c, 0)-(c+1, 0) live INSIDE strip 0 ("H", r=0)!!
        # Wait: let's check BOTH top-row and bot-row horizontal!
        # In the cell for strip 0: row r=0 is ("T", c, 0) [which IS the bottom row of strip 0 = b_c of LOWER seam!],
        # and row r=W-1 is ("T", c, W-1) [top row of strip 0 = a_c of UPPER seam!].
        # Wait: in our two-strip model, strip 0 has:
        #   - interior rows r=1..W-2 (untouched!)
        #   - row r=W-1: a_c of UPPER seam -> touched by gates on UPPER seam! So H(c, W-1) IS dressed by U8!
        #   - row r=0: b'_c of LOWER seam -> touched by gates on LOWER seam! Wait: in LOWER seam, row 0 IS identically situated as row 0 of strip 1! So H(c, 0) IS dressed by U8 on (5, 6)!
        # WAIT: BOTH H(c, W-1) and H(c, 0) belong to strip 0 (once each)!
        # H8 = SV(1,5) + SD(2,5) + H_top(1,2) + H_bot(5,6) sums:
        #   SV at upper seam of strip 0 -> 1 per col
        #   SD at upper seam of strip 0 -> 1 per col
        #   H(r=W-1) of strip 0 -> 1 per col
        #   H(r=0) of strip 0 -> 1 per col!! Total = 4 bonds per column — ZERO double counting!
        # Wait: verify! In lower seam, strip 0's r=0 is paired with strip -1's r=W-1; by translation invariance of the periodic tiling, the RDM of (b1, b2) at upper seam equals the RDM of ((c,0), (c+1,0)) at lower seam!
        O_sv, e_sv = build_dressed_op(hm_f, dh_m, hn_m, (1, 5), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O_sd, e_sd = build_dressed_op(hp_f, dh_p, hn_p, (2, 5), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O_ht, e_ht = build_dressed_op(hp_f, dh_p, hn_p, (1, 2), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O_hb, e_hb = build_dressed_op(hp_f, dh_p, hn_p, (5, 6), U8_gl, u_floats, u_deltas, u_fnorms, 8)
        O8_sum = O_sv + O_sd + O_ht + O_hb
        e8_sum = e_sv + e_sd + e_ht + e_hb + Decimal(4) * DEC_U * dec_fnorm_fast(O8_sum) + Decimal(4 * 64) * DEC_ETA
        norm_H8 = Decimal("3.0") # 4 operators each of exact norm 3/4

        # Top-interior (r=W-2 <-> W-1) shifted by m=3 around c-1..c+1:
        r_t3_tv = ref_rdm(3, [(1, W - 2), (0, W - 1), (1, W - 1), (2, W - 1)])
        r_t3_td = ref_rdm(3, [(2, W - 2), (0, W - 1), (1, W - 1), (2, W - 1)])
        r_b3 = ref_rdm(3, [(0, 0), (1, 0), (2, 0)])
        U7t_gl = [(2, [(2, 5)]), (1, [(4, 2), (5, 3)]), (0, [(1, 4), (2, 5), (3, 6)])]
        O_tv, e_tv = build_dressed_op(hm_f, dh_m, hn_m, (0, 2), U7t_gl, u_floats, u_deltas, u_fnorms, 7)
        O_td, e_td = build_dressed_op(hp_f, dh_p, hn_p, (0, 2), U7t_gl, u_floats, u_deltas, u_fnorms, 7)

        # Bot-interior (r=0 <-> r=1): if W == 2, row 1 IS W-1, which IS touched by gates!
        # Check W >= 3 vs W == 2: in our submission W=8 >= 3, so r=1 and r=W-2 are distinct interior rows!
        if W < 3:
            raise RuntimeError("Bulk fast-path requires W >= 3 (use K_L + K_R == L for W=2)")
        r_t3 = ref_rdm(3, [(0, W - 1), (1, W - 1), (2, W - 1)])
        r_b3_bv = ref_rdm(3, [(0, 0), (1, 0), (2, 0), (1, 1)])
        r_b3_bd = ref_rdm(3, [(0, 0), (1, 0), (2, 0), (0, 1)]) # note: col shifted by +1 so bond (c+1,0)-(c,1) is q4->q6 in (c..c+2)!
        U7b_gl = [(2, [(1, 4)]), (1, [(3, 1), (4, 2)]), (0, [(0, 3), (1, 4), (2, 5)])]
        O_bv, e_bv = build_dressed_op(hm_f, dh_m, hn_m, (4, 6), U7b_gl, u_floats, u_deltas, u_fnorms, 7)
        O_bd, e_bd = build_dressed_op(hp_f, dh_p, hn_p, (4, 6), U7b_gl, u_floats, u_deltas, u_fnorms, 7)

        # Untouched interior bonds: H for r in 1..W-2, V and D for r in 1..W-3
        unch_specs = []
        for r in range(1, W - 1):
            info_u = ref_rdm(2, [(0, r), (1, r)])
            unch_specs.append((2, hp_f, dh_p, info_u, 0))
        for r in range(1, W - 2):
            info_v = ref_rdm(1, [(0, r), (0, r + 1)])
            unch_specs.append((1, hm_f, dh_m, info_v, 0))
            info_d = ref_rdm(2, [(1, r), (0, r + 1)])
            unch_specs.append((2, hp_f, dh_p, info_d, 0))

        # Evaluate float expectation & base operator error once on bulk reference RDMs
        rho8_ref = np.kron(r_top4[0], r_bot4[0])
        val8_f = float(np.sum(O8_sum * rho8_ref))
        dim8 = rho8_ref.shape[0]
        fn_r8 = dec_fnorm_fast(rho8_ref)
        rnd8_tr = gamma_dec(dim8 * dim8 + 1) * dec_fnorm_fast(O8_sum) * fn_r8 + Decimal(dim8 * dim8) * DEC_ETA
        base8_d = Decimal.from_float(val8_f) + e8_sum * (Decimal(dim8).sqrt() * fn_r8) + rnd8_tr

        rho_tv = np.kron(r_t3_tv[0], r_b3[0])
        rho_td = np.kron(r_t3_td[0], r_b3[0])
        rho_bv = np.kron(r_t3[0], r_b3_bv[0])
        rho_bd = np.kron(r_t3[0], r_b3_bd[0])

        def ref_base_7(rho7, O7, e7):
            vf = float(np.sum(O7 * rho7))
            fnr = dec_fnorm_fast(rho7)
            rt = gamma_dec(128 * 128 + 1) * dec_fnorm_fast(O7) * fnr + Decimal(128 * 128) * DEC_ETA
            sq128 = Decimal(128).sqrt()
            return vf, Decimal.from_float(vf) + e7 * sq128 * fnr + rt

        v_tv, b_tv = ref_base_7(rho_tv, O_tv, e_tv)
        v_td, b_td = ref_base_7(rho_td, O_td, e_td)
        v_bv, b_bv = ref_base_7(rho_bv, O_bv, e_bv)
        v_bd, b_bd = ref_base_7(rho_bd, O_bd, e_bd)

        unch_bases = []
        for m_u, op_u, dh_u, inf_u, off_u in unch_specs:
            rho_u = inf_u[0]
            vf = float(np.sum(op_u * rho_u))
            fnr = dec_fnorm_fast(rho_u)
            rt = gamma_dec(17) * dec_fnorm_fast(op_u) * fnr + Decimal(16) * DEC_ETA
            bd = Decimal.from_float(vf) + dh_u * DEC_2 * fnr + rt
            unch_bases.append((m_u, inf_u, vf, bd))

        n_bulk = len(bulk_cols)
        tot_f += n_bulk * (val8_f + v_tv + v_td + v_bv + v_bd + sum(x[2] for x in unch_bases))
        op_3q = Decimal("0.75")
        for c in bulk_cols:
            # 8q seam bonds cover cols [c-1, c+3) -> d_L[c-1], d_R[c+3]
            err8 = bulk_col_shift(r_top4, r_bot4, d_L[c - 1], d_R[c + 3])
            tot_hi += base8_d + (norm_H8 + e8_sum) * err8

            # Top interior tv & td: cols [c-1, c+2)
            etv = bulk_col_shift(r_t3_tv, r_b3, d_L[c - 1], d_R[c + 2])
            etd = bulk_col_shift(r_t3_td, r_b3, d_L[c - 1], d_R[c + 2])
            tot_hi += b_tv + (op_3q + e_tv) * etv + b_td + (op_3q + e_td) * etd

            # Bot interior bv: cols [c-1, c+2); bd: bond (c+1, 0)-(c, 1) has lower strip gates around c+1 so [c, c+3)!
            ebv = bulk_col_shift(r_t3, r_b3_bv, d_L[c - 1], d_R[c + 2])
            ebd = bulk_col_shift(r_t3, r_b3_bd, d_L[c], d_R[c + 3])
            tot_hi += b_bv + (op_3q + e_bv) * ebv + b_bd + (op_3q + e_bd) * ebd

            # Untouched interior
            for m_u, inf_u, _, bd_u in unch_bases:
                eu = bulk_col_shift(inf_u, None, d_L[c], d_R[c + m_u])
                tot_hi += bd_u + op_3q * eu

    denom_sites = Decimal(W * L)
    e_hi_dec = tot_hi / denom_sites
    return {
        "e_float": tot_f / (W * L),
        "e_hi_dec": e_hi_dec,
        "mu_col": mu_col,
        "bonds": bonds_out,
    }


def main():
    getcontext().rounding = ROUND_CEILING
    lo_str = verify_lower_bound()
    A_list = decode_and_refine_mps()
    res = certify_strip(A_list)
    e_hi = res["e_hi_dec"]
    # Format tight outward 8-decimal ceiling string (exact Fraction/Decimal representation accepted by physics_claim.py)
    hi_quant = e_hi.quantize(Decimal("0.00000001"), rounding=ROUND_CEILING)
    if hi_quant < e_hi:
        raise RuntimeError("Outward rounding direction violation")
    print(f"float_energy={res['e_float']:.10f} exact_hi={e_hi}")
    print(json.dumps({"interval": [lo_str, str(hi_quant)]}))


if __name__ == "__main__":
    main()
