###############################################################################
# Build settings of HOL Light, included by the Makefile.                      #
#                                                                             #
# Each setting is remembered in 'config.mk', so it only has to be given once: #
# e.g. 'make HOLLIGHT_USE_MODULE=1' (or 'HOLLIGHT_USE_MODULE=1 make') records #
# it, and later plain 'make' invocations reuse it until a different value is  #
# given explicitly. 'make distclean' forgets the settings.                    #
#                                                                             #
# config.mk is only read here (it is not included as a makefile), and it is   #
# only written by the recipe of the 'config.mk' target below, so previewing   #
# or querying a build ('make -n', 'make -q') never changes a saved setting.   #
#                                                                             #
# To add a setting, add its name to SETTINGS and define <name>_DEFAULT.       #
###############################################################################

CONFIG_FILE=config.mk

SETTINGS=HOLLIGHT_USE_MODULE HOLLIGHT_DEBUG_INFO HOLLIGHT_VERBOSE

# HOLLIGHT_USE_MODULE: if set to 1, build hol_lib.cmo and make hol.sh use it.
# NOTE: This extends the trusted base of HOL Light to include the inliner
# script, inline_load.ml. inline_load.ml is an OCaml program that receives
# an HOL Light proof and replaces the loads/loadt/needs function invocations
# with their actual contents. Please turn this flag on only if having this
# additional trusted base is considered okay.

HOLLIGHT_USE_MODULE_DEFAULT=0

# HOLLIGHT_DEBUG_INFO (OCaml 4.14 and above only; ignored on older versions):
# if set to 0, hol.sh starts the toplevel with debug information turned off.
# Phrases are then compiled without debug events, so exception backtraces
# (Printexc.record_backtrace true) show "unknown location" instead of file
# names and line numbers. The debug events of every phrase that defines a
# function are kept in memory outside the OCaml heap for the rest of the
# session, so turning them off reduces the memory use of long sessions.
# The default is 1 (debug info kept, as in the stock OCaml toplevel). The
# setting is compiled into hol_config.cmo, which is linked into ocaml-hol,
# and is applied by hol_debug_info.ml when ocaml-hol starts; changing it does
# not recompile hol_lib. At runtime, the environment variable
# HOLLIGHT_DEBUG_INFO ("0" or "1") overrides it.

HOLLIGHT_DEBUG_INFO_DEFAULT=1

# HOLLIGHT_VERBOSE: if set to 0, the flags 'verbose' and 'report_timing' of
# lib.ml are initially false, so that the informative output of automated
# rules (e.g. MESON's "solved at ..." lines) and their timing reports are not
# printed, neither while the core library is loaded nor afterwards, until the
# flags are set to true. The default is 1 (print the output). The setting is
# compiled into hol_config.cmo (see hol_config.mli), which is linked into
# ocaml-hol, hol_lib.cma/cmxa and the programs linked with them, so it also
# applies to e.g. UnitTests/*.native. Changing it does not recompile hol_lib,
# only relinks. At runtime, the environment variable HOLLIGHT_VERBOSE
# ("0" or "1") overrides it.

HOLLIGHT_VERBOSE_DEFAULT=1

# $(call saved_setting,NAME,FILE,PREFIX): the value in the first line of FILE
# of the form 'PREFIXNAME=value', or empty if there is none.

saved_setting=$(shell sed -n 's/^$(3)$(1)=//p' $(2) 2>/dev/null | head -n 1)

# A setting given on the command line or in the environment wins; otherwise
# the one saved in config.mk is used; otherwise its default.

define load_setting
ifeq ($$(origin $(1)),undefined)
$(1):=$$(or $$(call saved_setting,$(1),$(CONFIG_FILE)),$$($(1)_DEFAULT))
endif
endef

$(foreach s,$(SETTINGS),$(eval $(call load_setting,$(s))))

# $(call settings_now,NAMES): 'NAME=value' for the current values of NAMES.
# $(call settings_in,NAMES,FILE,PREFIX): the same for the values in FILE.

settings_now=$(foreach s,$(1),$(s)=$($(s)))
settings_in=$(foreach s,$(1),$(s)=$(call saved_setting,$(s),$(2),$(3)))

# $(eval $(call force_if_changed,TARGET,NAMES,PREFIX)): rebuild TARGET when
# the settings NAMES recorded in it (as 'PREFIXNAME=value' lines) differ from
# the current ones. This compares the values themselves rather than
# timestamps, which may be too coarse to order config.mk and the files
# generated from it when a setting is changed quickly. When nothing has
# changed, make has no recipe to run: 'make -q' reports up to date and 'make'
# says there is nothing to do.

define force_if_changed
ifneq ($$(call settings_now,$(2)),$$(call settings_in,$(2),$(1),$(3)))
$(1): FORCE
endif
endef

# Save the settings.

$(eval $(call force_if_changed,$(CONFIG_FILE),$(SETTINGS),))

$(CONFIG_FILE):
	printf '%s\n' $(call settings_now,$(SETTINGS)) > $(CONFIG_FILE)

FORCE:
