/**
 *    Name:        logmacro.h
 *    Description: stand-in for MAME's logmacro.h: the chips' log lines go nowhere
 *    Version:     0.1.0
 *    Created:     22-12-2026
 *    Modified:    22-12-2026
 *    Author:      Sebastian Toyos
 *
 *    license:BSD-3-Clause
 */
#pragma once

#define LOG(...) do { } while (0)
#define LOGMASKED(mask, ...) do { } while (0)
